import Kawasaki.Isonormal
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! Standard normal coordinates on an arbitrary product probability
space, including an empty index set. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open ProbabilityTheory
open scoped ENNReal
namespace NormalCoordinates

def law (ι : Type) := Measure.infinitePi (fun _ : ι => gaussianReal 0 1)

instance prob (ι : Type) : IsProbabilityMeasure (law ι) := by unfold law; infer_instance

theorem eval (i : ι) : MeasurePreserving (fun w => w i) (law ι) (gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi _ i

theorem independent (ι : Type) : iIndepFun (fun i (w : ι → ℝ) => w i) (law ι) :=
  iIndepFun_infinitePi (X := fun _ => id) (P := fun _ : ι => gaussianReal 0 1) (fun _ => measurable_id)

theorem lp (i : ι) : MemLp (fun w => w i) 2 (law ι) :=
  (memLp_id_gaussianReal' _ (by norm_num)).comp_measurePreserving (eval i)

def coord (i : ι) : Lp ℝ 2 (law ι) := (lp i).toLp _

theorem coord_eq (i : ι) : ∀ᵐ w ∂law ι, coord i w = w i := (lp i).coeFn_toLp

theorem mean (i : ι) : ∫ w, w i ∂law ι = 0 := by
  simpa using ((integral_map (eval i).measurable.aemeasurable
    (measurable_id.aestronglyMeasurable (μ := (law ι).map (fun w => w i)))).symm.trans
    (by rw [(eval i).map_eq]; exact integral_id_gaussianReal))

theorem variance (i : ι) : ∫ w, (w i)^2 ∂law ι = 1 := by
  have he := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable,integral_id_gaussianReal] at he
  simp only [sub_zero,NNReal.coe_one] at he
  rw [← integral_map (eval i).measurable.aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ => x^2) _ by fun_prop),(eval i).map_eq]
  exact he

theorem orthogonal (ι : Type) : Orthonormal ℝ (coord (ι := ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [random_inner,integral_congr_ae (show (fun w => coord i w * coord j w) =ᵐ[law ι]
      fun w => w i * w j by filter_upwards [coord_eq i,coord_eq j] with w hi hj; rw [hi,hj])]
  split
  · subst j; simpa [sq] using variance i
  · rename_i hij
    have he := ((independent ι).indepFun hij).integral_mul_eq_mul_integral
      (lp i).aestronglyMeasurable (lp j).aestronglyMeasurable
    rw [mean,zero_mul] at he
    exact he

end NormalCoordinates
end Kawasaki
