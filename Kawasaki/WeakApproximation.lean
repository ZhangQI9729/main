import Kawasaki.MomentCauchy

/-! Comparing two continuous approximants via a common lattice variable.
The lattice limit at any pair of fixed cutoffs is taken first. -/
open MeasureTheory Filter Finset Real
noncomputable section
namespace Kawasaki

theorem sum_power_bound {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    (x+y)^p ≤ 2^p * (x^p + y^p) := by
  have h := Real.rpow_le_rpow (add_nonneg hx hy) (show x+y ≤ 2 * max x y by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)) hp
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hx)] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total x y with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

theorem norm_pair_power {E : Type*} [NormedAddCommGroup E] {p : ℝ} (hp : 0 ≤ p) (x y u : E) :
    ‖x-y‖^p ≤ 2^p * (‖u-x‖^p + ‖u-y‖^p) := by
  apply le_trans _ (sum_power_bound (norm_nonneg _) (norm_nonneg _) hp)
  apply Real.rpow_le_rpow (norm_nonneg _) _ hp
  rw [norm_sub_rev u x]
  simpa only [dist_eq_norm] using dist_triangle x u y

variable {E F : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] {I : ℕ → Type*} [∀ n, Fintype (I n)] {w : ∀ n, I n → ℝ}
    {U : ∀ n, I n → E} {μ : Measure E} [IsFiniteMeasure μ]

theorem WeakArray.approx (h : WeakArray w U μ) (hw : ∀ n x, 0 ≤ w n x)
    {f : ℕ → E → F} (hf : ∀ j, Continuous (f j)) (V : ∀ n, I n → F)
    (he : ∀ p : ℝ, 1 ≤ p → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∑ x, w n x * ‖V n x - f j (U n x)‖^p ≤ ε) :
    MomentCauchy μ f := by
  intro p hp ε hε
  have hp' := zero_le_one.trans hp
  let δ := ε / (2 * 2^p)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he p hp δ (by unfold δ; positivity))
  refine ⟨N, fun i hi j hj => ?_⟩
  refine (h.moment hw (((hf i).sub (hf j)).norm.rpow_const (fun _ => .inr hp'))
    (fun _ => by positivity) (C := ε) ?_).2
  filter_upwards [hN i hi,hN j hj] with n h1 h2
  apply (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
    (norm_pair_power hp' (f i (U n x)) (f j (U n x)) (V n x)) (hw n x))).trans
  simp only [mul_left_comm (w _ _) ((2:ℝ)^p),← mul_sum,mul_add,sum_add_distrib]
  rw [← mul_add]
  apply (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ (2:ℝ)^p)).trans
  unfold δ
  field_simp; linarith

end Kawasaki
