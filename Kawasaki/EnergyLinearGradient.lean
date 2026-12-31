import Kawasaki.EnergyLinearBalance

/-! Uniform integrated H¹ estimate for the difference from the linear convolution. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}
variable {ht : 0 ≤ T} {w : Noise T} {X Y Z : Trajectory T} {p : Phase}

theorem loc_square_int (hf : MemLp f 8 (timeLaw T)) :
    Integrable (fun r => ‖loc (f r)‖^2) (timeLaw T) := by
  have hs : -1 < roughOrder := by norm_num [roughOrder]
  have he : loc (0 : Rough H) = 0 := by simpa using loc_sub (0 : Rough H) 0
  apply ((two_pow hf).const_mul ((√(8*sobCost (-1) roughOrder))^2)).mono'
    (((loc_cont H).comp_aestronglyMeasurable hf.aestronglyMeasurable).norm.pow 2)
  refine ae_of_all _ fun r => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← mul_pow]
  have hh : ‖loc (f r) - loc 0‖ ≤ √(8*sobCost (-1) roughOrder) * ‖f r - 0‖ :=
    place_lip H hs _ _
  rw [he,sub_zero,sub_zero] at hh
  exact pow_le_pow_left₀ (norm_nonneg _) hh _

theorem SameIncrements.gradient_bound (h : SameIncrements ν A χ T x y f) (ht : 0 ≤ T)
    (hx : Ready M D χ T φ x f) (hy : Ready M D 0 T φ y 0) (hn : 0 < ν) :
    ∃ B, ∀ J : ℕ, (∫ r, gradient J (x r-y r) ∂timeLaw T) ≤ B := by
  let F r := 2/ν * (A^2*‖loc (x r)‖^2 + χ^2*‖loc (f r)‖^2)
  have hi : Integrable F (timeLaw T) :=
    (((loc_square_int (time_cont_lp hx.cont.continuousOn T)).const_mul _).add
      ((loc_square_int hx.cube).const_mul _)).const_mul _
  refine ⟨((∫ r, F r ∂timeLaw T)+‖loc (x 0-y 0)‖^2)/ν,fun J => ?_⟩
  have hg : Integrable (fun r => gradient J (x r-y r)) (timeLaw T) :=
    time_int ((gradient_cont H J).comp (hx.cont.sub hy.cont)) T
  have hb := h.balance ht hx hy J
  have hu := integral_mono (hb.int.add (hg.const_mul ν)) hi (fun r => linear_flux hn A χ J (x r) (y r) (f r))
  rw [integral_add' hb.int (hg.const_mul ν),integral_const_mul] at hu
  apply (le_div_iff₀' hn).mpr
  linarith only [hu, hb.eq T ⟨ht,le_rfl⟩,mSq_nn J (x T-y T),mSq_le J (x 0-y 0)]

end Kawasaki.Energy

