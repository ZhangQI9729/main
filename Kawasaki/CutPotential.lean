import Kawasaki.WickDirection
import Kawasaki.CanonicalLaw

/-! The finite and limiting potentials have the same Gaussian
reference and the coefficients from the stationary martingale problem. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Reversal
open RealMode Quadratic
variable {ρ : Plane → ℝ} {D M s a d ν A χ r q : ℝ} {J n : ℕ} {i : RealMode}


open Wick
variable {E : Spectrum → ℝ}

def cutPotential (M a d ν A χ : ℝ) (J : ℕ) (x : Modes) :=
  A/(1/(a*d^2))*cutEnergy M (wickScale a d ν) 2 J x -
    χ/(2*(1/(a*d^2)))*cutEnergy M (wickScale a d ν) 4 J x

def potentialModes (M a d ν A χ : ℝ) (E : Spectrum → ℝ) :=
  potential M a d ν A χ E ∘ assemble (M:ℂ)

theorem cut_quartic (H : Cutoff ρ) (M a d ν A χ : ℝ) (hi : i ∈ cut J) (x : Modes) :
    Quartic (line (cutPotential M a d ν A χ J) i x) :=
  (cut_two _ _ hi x).1.lin (cut_four H (-1) _ _ hi x).1 _ _

theorem cut_grad (H : Cutoff ρ) (s M a d ν A χ : ℝ) (hi : i ∈ cut J) (x : Modes) :
    first (line (cutPotential M a d ν A χ J) i x) =
      wickScale a d A * x i - wickScale a d χ *
        coordinates H s (Chaos.power H s (wickScale a d ν) 3 true J (assemble M x)) i := by
  rw [show line (cutPotential M a d ν A χ J) i x =
    (fun t => A/(1/(a*d^2))*line (cutEnergy M (wickScale a d ν) 2 J) i x t -
      χ/(2*(1/(a*d^2)))*line (cutEnergy M (wickScale a d ν) 4 J) i x t) from rfl,
    first_lin,(cut_two _ _ hi x).2,(cut_four H s _ _ hi x).2]
  unfold wickScale
  ring

theorem cut_limit (hD : 0 < wickScale a d ν) (A χ : ℝ)
    (hE : EnergyLimit M (wickScale a d ν) 4 E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ᵐ x ∂product (weight (wickScale a d ν)),
      Tendsto (fun n => cutPotential M a d ν A χ (φ n) x) atTop
        (𝓝 (potentialModes M a d ν A χ E x)) := by
  have ht : EnergyLimit M (wickScale a d ν) 2 (energy M (wickScale a d ν)) :=
    ⟨energy_meas _ _,sharp_limit hD _⟩
  obtain ⟨u,hu,hu'⟩ := ht.probability.exists_seq_tendsto_ae
  obtain ⟨v,hv,hv'⟩ := (hE.probability.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨u ∘ v,hu.comp hv,?_⟩
  have hm := (OU.assemble_meas M).aemeasurable (μ := product (weight (wickScale a d ν)))
  filter_upwards [ae_of_ae_map hm hu',ae_of_ae_map hm hv'] with x hx hy
  exact ((hx.comp hv.tendsto_atTop).const_mul _).sub (hy.const_mul _)

theorem eventual_cut (i : RealMode) : ∀ᶠ J in atTop, i ∈ cut J :=
  (cut_cofinal.eventually (eventually_ge_atTop {i})).mono fun _ h =>
    h (Finset.mem_singleton_self i)

end Kawasaki.Reversal

