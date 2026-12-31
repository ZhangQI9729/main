import Kawasaki.FrozenRate

/-! Compensation on deterministic intervals for arbitrary state marks. -/
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S}
    {a b : ℝ}

theorem diagonal_eq (J : JumpSystem S B) (G : S → S → ℝ) (hg : ∀ x, G x x = 0) (x : S) :
    J.diagonal G x = ∑ u, J.rate x u * G x (J.dest x u) := by
  simp only [diagonal,L_apply,hg,sub_zero]

theorem mesh_split (J : JumpSystem S B) (X : ℝ → Ω → S) (hab : a ≤ b)
    (G : S → S → ℝ) (hg : ∀ x, G x x = 0) (w : Ω) (n : ℕ) :
    timeSum a b n (fun s t => J.dynkin X (G (X s w)) s t w) =
    timeSum a b n (fun s t => G (X s w) (X t w)) -
      timeSum a b n (fun s t => occupation X (J.L (G (X s w))) s t w) := by
  unfold timeSum
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i hi => by dsimp only; rw [dynkin_of_le (node_bounds hab hi).2.1,hg,sub_zero]

namespace Chain
variable (h : Chain ℓ μ X)
include h

theorem stateSum_bound (G : S → S → ℝ) {M : ℝ} (hb : ∀ x y, |G x y| ≤ M) (w : Ω) :
    |h.stateSum a b G w| ≤ M * h.jumpCount a b w := by
  rw [← h.jumpSum_const]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => hb _ _)

theorem mesh_bound (hab : a ≤ b) (G : S → S → ℝ) (hg : ∀ x, G x x = 0) (w : Ω) (n : ℕ) :
    ‖timeSum a b n (fun s t => J.dynkin X (G (X s w)) s t w)‖ ≤
      ‖G‖ * h.jumpCount a b w + ‖fun x => J.L (G x)‖*(b-a) := by
  rw [mesh_split J X hab G hg,Real.norm_eq_abs,← h.jumpSum_const]
  apply (abs_sub _ _).trans
  apply add_le_add
  · exact (h.regular w).partition_le hab G hg (norm_nonneg G) (fun x y => by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (G x) y).trans (norm_le_pi_norm G x)) n
  let C := ‖fun x => J.L (G x)‖
  have he := timeSum_telescope hab n (fun s t => C * (t-s)) (by simp)
    (fun _ _ _ _ _ => by ring)
  dsimp only at he
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← Real.norm_eq_abs]
  apply (occupation_bound _ _ _ _ _).trans
  rw [abs_of_nonneg (sub_nonneg.mpr (node_bounds hab hi).2.1)]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (fun x => J.L (G x)) _) (sub_nonneg.mpr
    (node_bounds hab hi).2.1)

variable [Nonempty S] [IsProbabilityMeasure μ]

theorem stateSum_allLp (hab : a ≤ b) (G : S → S → ℝ) (hg : ∀ x, G x x = 0) :
    AllLp μ (h.stateSum a b G) := by
  apply (h.count_allLp hab).mono
    (((h.stateSum_adapted hab G hg).mono (h.past.le b) le_rfl).aestronglyMeasurable) (C := ‖G‖)
  intro w
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (h.jumpCount_nonneg _ _ _)]
  exact h.stateSum_bound _ (fun x y => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (G x) y).trans (norm_le_pi_norm G x)) _

theorem state_compensation (hr : ℓ.Runs a) (hab : a ≤ b)
    {A : Set Ω} (ha : MeasurableSet[h.past a] A) (G : S → S → ℝ) (hg : ∀ x, G x x = 0) :
    (∫ w in A, h.stateSum a b G w ∂μ) = ∫ w in A, occupation X (J.diagonal G) a b w ∂μ := by
  let f (n : ℕ) (w : Ω) := timeSum a b n (fun s t => J.dynkin X (G (X s w)) s t w)
  let g (w : Ω) := h.stateSum a b G w - occupation X (J.diagonal G) a b w
  have ht (w : Ω) : Tendsto (fun n => f n w) atTop (𝓝 (g w)) := by
    simp only [f,mesh_split J X hab G hg]
    exact (tendsto_nhds_of_eventually_eq ((h.regular w).recover hab G hg)).sub
      (h.freeze_limit hab G w)
  have he := tendsto_integral_of_dominated_convergence (μ := μ.restrict A)
    (fun w => ‖G‖ * h.jumpCount a b w + ‖fun x => J.L (G x)‖*(b-a))
    (F := f) (f := g) (fun n => (h.mesh_zero hr hab ha G n).1.integrableOn.aestronglyMeasurable)
    (((h.count_allLp hab).integrable.const_mul _).add (integrable_const _)).integrableOn
    (fun n => Eventually.of_forall fun w => h.mesh_bound hab G hg w n) (Eventually.of_forall ht)
  have hz : (∫ w in A, g w ∂μ) = 0 := tendsto_nhds_unique he
    (tendsto_nhds_of_eventually_eq (Eventually.of_forall fun n => (h.mesh_zero hr hab ha G n).2))
  unfold g at hz
  rw [integral_sub (h.stateSum_allLp hab G hg).integrable.integrableOn
      (h.occupation_integrable _ _ _).integrableOn] at hz
  exact sub_eq_zero.mp hz

end Chain
end Kawasaki.JumpSystem

