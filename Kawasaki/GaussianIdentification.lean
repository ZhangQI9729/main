import Kawasaki.GibbsDensity
import Kawasaki.StableMain

/-! §7, p:gaussian-identification. Equality with e:gibbs includes both
the cutoff definition of the energy and the finite positive partition
function. For χ = 0 the fourth energy drops out. -/
open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate NNReal ENNReal
noncomputable section
namespace Kawasaki
variable {D a d ν A M : ℝ} {k : Frequency} {i : RealMode}
namespace Wick
open RealMode Quadratic

variable {χ : ℝ}

def potential (M a d ν A χ : ℝ) (E₄ : Spectrum → ℝ) (u : Spectrum) :=
  A/(1/(a*d^2)) * energy M (wickScale a d ν) u - χ/(2*(1/(a*d^2))) * E₄ u

def EnergyLimit (M D : ℝ) (m : ℕ) (W : Spectrum → ℝ) :=
  Measurable W ∧ Tendsto (fun J => eLpNorm (sharpEnergy D m J - W) 2 (reference M D))
    atTop (𝓝 0)

def Canonical (M a d ν A χ : ℝ) (Φ : ProbabilityMeasure Spectrum) : Prop :=
  let D := wickScale a d ν
  EnergyLimit M D 2 (energy M D) ∧
  ∃ (E₄ : Spectrum → ℝ) (Z : ℝ), (χ ≠ 0 → EnergyLimit M D 4 E₄) ∧
    Normalized (reference M D) Φ (potential M a d ν A χ E₄) Z

theorem gaussian_gibbs (M : ℝ) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν)
    (hA : A < 4*π^2*ν) :
    Canonical M a d ν A 0 (OU.gaussianField M a d ν A) := by
  have hD := scale_pos ha hd hν
  have he := quadratic_law M hD (scale_gap ha hd hA)
  rw [shift_coeff ha hd hν] at he
  refine ⟨⟨energy_meas _ _,sharp_limit hD M⟩,0,partition M (wickScale a d ν) (wickScale a d A),
    fun h => (h rfl).elim,?_⟩
  have hp : potential M a d ν A 0 0 =
      fun u => wickScale a d A / 2 * energy M (wickScale a d ν) u := by
    funext u
    simp only [potential,zero_div,zero_mul,sub_zero,wickScale]
    ring
  rw [hp]
  exact normalized_of_probability (measurable_const.mul (energy_meas _ _)) (exp_pos _) he

theorem gaussian_identification {ρ : Plane → ℝ} (H : Cutoff ρ) (M : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hA : A < 4*π^2*ν) :
    StationaryMarginal H M a d ν A 0 (OU.gaussianField M a d ν A) ∧
    Canonical M a d ν A 0 (OU.gaussianField M a d ν A) ∧
    (OU.gaussianField M a d ν A : Measure Spectrum).map read =
      product (fun i => (wickScale a d ν * rate i - wickScale a d A)⁻¹) := by
  refine ⟨OU.stationary_marginal H M ha hd hν hA,gaussian_gibbs M ha hd hν hA,?_⟩
  change ((product (OU.equilibriumVar a d ν A)).map (assemble M)).map read = _
  rw [Measure.map_map read_meas (OU.assemble_meas M),← shift_coeff ha hd hν]
  simp only [Function.comp_def,read_assemble,Measure.map_id']
  exact congrArg product (funext (shift_precision (scale_pos ha hd hν) _))

end Wick
end Kawasaki
