import Kawasaki.DualNoiseConverse
import Kawasaki.WindowProblem

/-! p:subseq-mp. One J₁ limit in regularity −s suffices for every polynomial test. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison JumpSystem
variable {T s a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {ℓ : ∀ n, ((K n).gridHeat (β n) ha b).Schedule}
    {hx : ∀ n, Chain (ℓ n) (μ n) (X n)}
variable {ν A χ M : ℝ} {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : FieldVersions H W} {G L : W × ℝ → Rough H} {D : ℝ → W → ClassicalDual}
    {Z : W → DPath T (Little H (-s))} {hs : 0 < s}


theorem weak_window_one
    (ht : 0 ≤ T) (hs' : s ≤ 1) (hs : 0 < s)
    (hl : WeakLimit μ (fun n => (hx n).window T (observedField H (-s) K d b n)) P (Y.path hs T)) :
    WeakLimit μ (fun n => (hx n).window T (observedField H (-1) K d b n)) P
      (Y.path zero_lt_one T) := by
  rcases hs'.eq_or_lt with rfl|hl'
  · exact hl
  have he : (-1:ℝ) < -s := neg_lt_neg hl'
  refine hl.mapping (DPath.cut (lipschitz_weaken H he) (le_refl T))
    (fun n => (hx n).measurable_window ht _) (Y.path_meas _ ht)
    (Eventually.of_forall fun n => ae_of_all _ fun w => ?_)
    (ae_of_all _ fun w => ?_)
    (ae_of_all _ fun w => DPath.cut_continuousAt _ _
      (continuousOn_iff_continuous_restrict.mp (Y.continuous hs w |>.mono (Icc_subset_Ici_self))))
  · apply DPath.ext
    intro t
    exact (weaken_field H he ((K n).gridX d b (X n t w))).symm
  · apply DPath.ext
    intro t
    change Y.field zero_lt_one t w = weaken H he (Y.field hs t w)
    apply coeff_injective H _
    rw [coeff_weaken]
    exact Y.consistent _ _ w t.property.1

theorem weak_window_chain
    (ht : 0 ≤ T) (hr : ∀ n, (ℓ n).Runs 0)
    (hl : WeakLimit μ (fun n => (hx n).window T (observedField H (-1) K d b n)) P
      (Y.path zero_lt_one T)) :
    ChainLimit (Y := Y.state zero_lt_one) hx (observedField H (-1) K d b)
      P (fun t => Y.measurable zero_lt_one (max 0 t))
      (fun w => (Y.state_cont zero_lt_one w).continuousOn) T := by
  refine ⟨ht,hr,fun r hr => ?_,?_⟩
  · simp only [FieldVersions.state,max_eq_left hr,max_self]
  have he : continuousWindow (Y.state zero_lt_one)
      (fun w => (Y.state_cont zero_lt_one w).continuousOn) T = Y.path zero_lt_one T := by
    funext w
    apply DPath.ext
    intro t
    exact congrFun (Y.state_eq zero_lt_one t.property.1) w
  rw [he]
  exact hl

end Kawasaki

