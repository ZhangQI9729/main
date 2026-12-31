import Kawasaki.SwapPath

/-! Finite weighted L² bounds for the good-event and bad-event terms in §5. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {A : Type*} [Fintype A]

def rms (w f : A → ℝ) := √(∑ x, w x * f x ^ 2)

variable {w v f g : A → ℝ} {C : ℝ}

theorem rms_nonneg (w f : A → ℝ) : 0 ≤ rms w f := sqrt_nonneg _

theorem rms_le (hc : 0 ≤ C) (h : ∑ x, w x * f x ^ 2 ≤ C^2) : rms w f ≤ C :=
  Real.sqrt_le_iff.mpr ⟨hc,h⟩

theorem rms_sq (hw : ∀ x, 0 ≤ w x) (f : A → ℝ) :
    rms w f ^ 2 = ∑ x, w x * f x ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => mul_nonneg (hw _) (sq_nonneg _))

theorem rms_weight (h : ∀ x, w x ≤ v x) (f : A → ℝ) : rms w f ≤ rms v f :=
  Real.sqrt_le_sqrt (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (h _) (sq_nonneg _))

theorem rms_mono (hw : ∀ x, 0 ≤ w x) (h : ∀ x, |f x| ≤ |g x|) : rms w f ≤ rms w g :=
  Real.sqrt_le_sqrt (sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (sq_le_sq.mpr (h _)) (hw _))

theorem rms_diff (hw : ∀ x, 0 ≤ w x) (f g : A → ℝ) :
    rms w (fun x => f x - g x) ≤ rms w f + rms w g := by
  simpa only [rms, sub_eq_add_neg, neg_sq] using weighted_triangle w f (fun x => -g x) hw

theorem abs_product (hw : ∀ x, 0 ≤ w x) (f g : A → ℝ) :
    (∑ x, w x * |f x| * |g x|) ≤ rms w f * rms w g := by
  simpa only [sq_abs, rms] using weighted_cauchy w (fun x => |f x|) (fun x => |g x|) hw

theorem rms_dominate (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ C)
    (h : ∀ x, |f x| ≤ C * |g x|) :
    rms w f ≤ C * rms w g := by
  apply rms_le (mul_nonneg hc (rms_nonneg _ _))
  rw [mul_pow, rms_sq hw, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw x)
  simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h x) 2

theorem rms_two_terms (hw : ∀ x, 0 ≤ w x) {h : A → ℝ} {D : ℝ} (hc : 0 ≤ C)
    (hd : 0 ≤ D) (hl : ∀ x, |f x| ≤ C * |g x| + D * |h x|) :
    rms w f ≤ C * rms w g + D * rms w h := by
  let u (x : A) := C * |g x|
  let t (x : A) := D * |h x|
  refine (rms_mono (f := f) (g := fun x => u x + t x) hw
    (fun x => (hl x).trans (le_abs_self _))).trans ?_
  exact (weighted_triangle w u t hw).trans
    (add_le_add (rms_dominate hw hc (fun x => by simp [u, abs_of_nonneg hc]))
      (rms_dominate hw hd (fun x => by simp [t, abs_of_nonneg hd])))

theorem rms_restrict (hv : ∀ i, 0 ≤ v i) (hvw : ∀ i, v i ≤ w i)
    {S E : ℝ} (hs : 0 ≤ S) (he : 0 ≤ E)
    (hf : rms w (fun i => f i ^ 2) ≤ S^2) (hm : ∑ i, v i ≤ E^4) :
    rms v f ≤ S * E := by
  have h1 : rms v (fun _ => 1) ≤ E^2 := by
    apply rms_le (sq_nonneg _)
    simpa [show (E^2)^2 = E^4 by ring] using hm
  have h2 := mul_le_mul ((rms_weight hvw _).trans hf) h1
    (rms_nonneg _ _) (sq_nonneg _)
  apply rms_le (mul_nonneg hs he)
  rw [mul_pow]
  simpa only [abs_of_nonneg (sq_nonneg (f _)), abs_one, mul_one] using
    (abs_product hv (fun i => f i ^ 2) (fun _ => 1)).trans h2

theorem sum_rms_le (u : A → ℝ) (hc : 0 ≤ C)
    (h : ∑ i, u i ^ 2 ≤ (Fintype.card A : ℝ) * C^2) :
    ∑ i, u i ≤ (Fintype.card A : ℝ) * C := by
  have hh := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : A => 1) u
  simp only [one_pow, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg _)).trans ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Real.sqrt_sq hc]

end Kawasaki

