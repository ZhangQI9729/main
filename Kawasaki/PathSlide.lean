import Kawasaki.InteriorMarks

/-! The logarithmic distortion of a small displacement of finitely many interior cuts tends to zero. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T r s : ℝ} {E : Type} [MetricSpace E]
variable {ι : Type} [Fintype ι] {u v : ι → Window T} {d : ℝ}

theorem ratio_bound (r : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (h : |b - a| ≤ (1 - Real.exp (-r)) * a) :
    b ≤ Real.exp r * a ∧ a ≤ Real.exp r * b := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have h3 : 2 - Real.exp (-r) ≤ Real.exp r := by
    linarith [Real.add_one_le_exp r,Real.add_one_le_exp (-r)]
  constructor
  · linarith [mul_le_mul_of_nonneg_right h3 ha]
  have hh : Real.exp (-r) * a ≤ b := by linarith
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hh
  exact hh

theorem Interior.perturb (hi : Interior u) (hr : 0 < r) :
    ∃ δ, 0 < δ ∧ ∀ v, moveCost (marks u) (marks v) < δ →
      ∃ e : Window T ≃o Window T, Control e r ∧ ∀ i, e (u i) = v i := by
  obtain ⟨d,hd,hs⟩ := hi.spaced
  have hp : 0 < 1 - Real.exp (-r) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨min d (min r ((1 - Real.exp (-r))*d)),by positivity,fun v hv => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := (lt_min_iff.mp hv).imp_right lt_min_iff.mp
  obtain ⟨e,he,he'⟩ := hs.slide hd h₁
  have hx (x y : Window T) : dist (e x) (e y) ≤ Real.exp r * dist x y ∧
      dist x y ≤ Real.exp r * dist (e x) (e y) := by
    apply ratio_bound r dist_nonneg
    rw [Subtype.dist_eq,Subtype.dist_eq,Real.dist_eq,Real.dist_eq,he,he]
    apply (abs_abs_sub_abs_le _ _).trans
    rw [add_sub_add_comm,add_sub_cancel_left]
    exact (shift_estimate hd _ _ _ _).trans
      (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hd).mpr h₃).le (abs_nonneg _))
  refine ⟨e,⟨hr.le,fun t => ?_,fun x y => (hx x y).1,fun x y => (hx x y).2⟩,he'⟩
  rw [Subtype.dist_eq,Real.dist_eq,he,abs_sub_comm,add_sub_cancel_left]
  exact (shift_bound hd _ _ _).trans h₂.le

end Kawasaki.DPath

