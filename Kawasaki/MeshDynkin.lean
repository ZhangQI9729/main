import Kawasaki.JumpCount
import Kawasaki.AllLp

/-! Centered Dynkin increments with the test function selected
from the initial state of the increment. -/
open MeasureTheory Real Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ → Ω → S}
    {a b s t : ℝ}

namespace Chain
variable (h : Chain ℓ μ X)
include h

theorem count_allLp [Nonempty S] (hab : a ≤ b) : AllLp μ (h.jumpCount a b) := by
  have hm := ((h.count_adapted hab).mono (h.past.le b) le_rfl).aestronglyMeasurable (μ := μ)
  apply AllLp.of_pow hm
  intro n
  apply (h.count_exp hab (Nat.cast_nonneg (α := ℝ) n)).1.mono' (hm.aemeasurable.norm.pow_const n).aestronglyMeasurable
  apply Eventually.of_forall; intro w
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
    Real.norm_eq_abs,abs_of_nonneg (h.jumpCount_nonneg a b w),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (h.jumpCount_nonneg _ _ _) (by linarith [add_one_le_exp (h.jumpCount a b w)]) _

theorem selected_zero (hr : ℓ.Runs s) (hst : s ≤ t)
    {A : Set Ω} (ha : MeasurableSet[h.past s] A) (G : S → S → ℝ) :
    Integrable (fun w => J.dynkin X (G (X s w)) s t w) μ ∧
    (∫ w in A, J.dynkin X (G (X s w)) s t w ∂μ) = 0 := by
  classical
  let E (x : S) := {w | X s w = x}
  have hm (x : S) : MeasurableSet[h.past s] (E x) :=
    MeasurableSpace.measurableSet_generateFrom (pastSets_single le_rfl x)
  let F (x : S) := (E x).indicator (J.dynkin X (G x) s t)
  have he : (fun w => J.dynkin X (G (X s w)) s t w) = fun w => ∑ x, F x w := by
    funext w; simp [F,E,Set.indicator]
  have hi (x : S) : Integrable (F x) μ :=
    (h.dynkin_int _ _ _).indicator (h.event _ _)
  rw [he]
  refine ⟨integrable_finset_sum _ (fun x _ => hi x),?_⟩
  rw [integral_finset_sum _ (fun x _ => (hi x).integrableOn)]
  apply sum_eq_zero
  intro x _
  rw [show F x = (E x).indicator (J.dynkin X (G x) s t) from rfl,
    setIntegral_indicator (h.event s x)]
  exact h.dynkin_centered _ hr hst (ha.inter (hm x))

theorem mesh_zero (hr : ℓ.Runs a) (hab : a ≤ b)
    {A : Set Ω} (ha : MeasurableSet[h.past a] A) (G : S → S → ℝ) (n : ℕ) :
    Integrable (fun w => timeSum a b n fun s t => J.dynkin X (G (X s w)) s t w) μ ∧
    (∫ w in A, timeSum a b n (fun s t => J.dynkin X (G (X s w)) s t w) ∂μ) = 0 := by
  have he (i : ℕ) (hi : i ∈ range (n+1)) :=
    h.selected_zero (hr.later (node_bounds hab hi).1)
      (node_bounds hab hi).2.1 (h.past.mono (node_bounds hab hi).1 _ ha) G
  unfold timeSum
  refine ⟨integrable_finset_sum _ (fun i hi => (he i hi).1),?_⟩
  rw [integral_finset_sum _ (fun i hi => (he i hi).1.integrableOn)]
  exact sum_eq_zero fun i hi => (he i hi).2

end Chain
end Kawasaki.JumpSystem

