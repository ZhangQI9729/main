import Kawasaki.BrownianFinite
import Mathlib.Probability.Independence.Process

/-! The processes themselves are jointly independent as random
elements of the coordinate path space. Their entire family is
independent of every time-zero random variable. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Kawasaki.DiagonalBracket
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {T : ℝ} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}
open BrownianTimes
variable (h : DiagonalBracket P 𝓕 T B v)
include h

omit [IsProbabilityMeasure P] in
theorem read_meas (i : ι) (r : Window T) : Measurable (B i r.val) :=
  ((h.diag i).left.mart.adapted r.property le_rfl).mono (𝓕.le _) le_rfl

theorem independent :
    iIndepFun (fun i w (t : Window T) => B i t.val w) P := by
  apply iIndepFun.iIndepFun_process (X := fun i (t : Window T) => B i t.val) h.read_meas
  intro I J
  let S := Finset.univ.biUnion J
  let D := B ∘ (Subtype.val : ↥I → ι)
  have he := finiteMarginals (h.reindex (f := (Subtype.val : ↥I → ι)) Subtype.val_injective) S
  have hg : iIndepFun (fun i w => observations S D w i) P :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i =>
      ((measurable_pi_apply i).comp he.meas).aemeasurable).2 he.law
  let r (i : I) (t : J i) : S := ⟨t.val,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,t.property⟩⟩
  exact hg.comp (fun i x t => x (r i t)) (fun i => measurable_pi_lambda _ fun _ => measurable_pi_apply _)

theorem independent_initial {E : Type} [MeasurableSpace E] {Z : W → E}
    (hz : Measurable[𝓕 0] Z) :
    IndepFun Z (fun w i (t : Window T) => B i t.val w) P := by
  have hz' := (hz.mono (𝓕.le _) le_rfl).aemeasurable (μ := P)
  apply IndepFun.indepFun_process (Y := fun i w (t : Window T) => B i t.val w) hz'
    (fun i => measurable_pi_lambda _ (h.read_meas i))
  intro I
  let D := B ∘ (Subtype.val : ↥I → ι)
  have hd := h.reindex (f := (Subtype.val : ↥I → ι)) Subtype.val_injective
  have he : IndepFun Z (fun w (t : Window T) (i : I) => D i t.val w) P := by
    apply IndepFun.indepFun_process (Y := fun (t : Window T) w (i : I) => D i t.val w) hz'
      (fun t => measurable_pi_lambda _ fun i => hd.read_meas i t)
    intro S
    have hi : IndepFun Z (observations S D) P :=
      indep_of_indep_of_le_left (finiteMarginals hd S).indep hz.comap_le
    exact hi.comp measurable_id (show Measurable (fun x : ↥I → ↥S → ℝ => fun t i => x i t) by fun_prop)
  exact he.comp measurable_id (show Measurable
    (fun x : Window T → ↥I → ℝ => fun i t => x t i) by fun_prop)

end Kawasaki.DiagonalBracket
