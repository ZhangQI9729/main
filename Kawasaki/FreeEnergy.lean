import Kawasaki.ModeParseval
import Kawasaki.StableMarginal

/-! The free field and the integrated sharp Wick square on the full
spectrum. The convergence statement is directly in the free law. -/
open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate NNReal ENNReal
noncomputable section
namespace Kawasaki
variable {D a d ν A M : ℝ} {k : Frequency} {i : RealMode}
namespace Wick
open RealMode Quadratic

def reference (M D : ℝ) : Measure Spectrum :=
  (product (weight D)).map (assemble M)

instance reference_prob (M D : ℝ) : IsProbabilityMeasure (reference M D) :=
  Measure.isProbabilityMeasure_map (OU.assemble_meas M).aemeasurable

theorem reference_read (M D : ℝ) : (reference M D).map read = product (weight D) := by
  rw [reference,Measure.map_map read_meas (OU.assemble_meas M)]
  simp only [Function.comp_def,read_assemble,Measure.map_id']

def energy (M D : ℝ) (u : Spectrum) := M^2 + squareLimit (weight D) (read u)

theorem energy_meas (M D : ℝ) : Measurable (energy M D) :=
  measurable_const.add ((Lp.stronglyMeasurable _).measurable.comp read_meas)

theorem sharp_meas (D : ℝ) (m J : ℕ) : Measurable (sharpEnergy D m J) := by
  have hH (n : ℕ) : Continuous (fun x => H n x (counterterm D J)) := by
    induction n using Nat.twoStepInduction with
    | zero => exact continuous_const
    | one => exact continuous_id
    | more n hi hj => exact (continuous_id.mul hj).sub (continuous_const.mul hi)
  have hh : Continuous (fun y : Spectrum × Torus =>
      H m (trigSum (disk J) y.1 y.2).re (counterterm D J)) :=
    (hH m).comp (Complex.continuous_re.comp
      (((trigSum_cont _).comp continuous_fst).eval continuous_snd))
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem sharp_limit (hD : 0 < D) (M : ℝ) :
    Tendsto (fun J => eLpNorm (sharpEnergy D 2 J - energy M D) 2 (reference M D))
      atTop (𝓝 0) := by
  let u := weight D
  let F (J : ℕ) := ∑ i ∈ cut J, term u i
  have ht : Tendsto F atTop (𝓝 (squareLimit u)) :=
    (term_summable (RealMode.weight_sum hD) (RealMode.weight_pos hD)).hasSum.comp cut_cofinal
  have he := Lp.tendsto_Lp_iff_tendsto_eLpNorm (fi := atTop) F (squareLimit u)
    (Lp.memLp (squareLimit u))
  rw [Lp.toLp_coeFn] at he
  apply (he.mp ht).congr
  intro J
  rw [reference,eLpNorm_map_measure (g := sharpEnergy D 2 J - energy M D)
    ((sharp_meas D 2 J).sub (energy_meas M D)).aestronglyMeasurable (OU.assemble_meas M).aemeasurable]
  apply eLpNorm_congr_ae
  filter_upwards [square_ae u (cut J)] with x hx
  change F J x - squareLimit u x =
    sharpEnergy D 2 J (assemble M x) - energy M D (assemble M x)
  rw [sharp_two,energy,read_assemble,add_sub_add_left_eq_sub]
  exact congrArg (· - squareLimit u x) hx

end Wick
end Kawasaki
