import Kawasaki.Annular

/-! §5, p:current. Algebra and pointwise Taylor estimates. The two multipliers
collect the uses of exchange integration by parts at the two endpoints. -/
open Real
noncomputable section
namespace Kawasaki

theorem abs_prod_bound {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |x*y| ≤ X*Y :=
  (abs_mul x y).le.trans (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

theorem abs_sum_bound {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |x+y| ≤ X+Y := (abs_add_le _ _).trans (add_le_add hx hy)

theorem abs_diff_bound {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |x-y| ≤ X+Y := (abs_sub _ _).trans (add_le_add hx hy)

theorem abs_pow_bound {x X : ℝ} (hx : |x| ≤ X) (n : ℕ) :
    |x^n| ≤ X^n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hx n

namespace Contact

/-- The dependence of t on the neighbor b contributes the explicit βq term. -/
theorem pair_identity (a b t s t₀ d e u v D β q : ℝ) (hb : b^2 = 1) :
    (a*b-t*s-β*q)*D - b*D*(a-t-d*u) - (u+t₀-β*q*s)*D*(b-s-e*v) =
      ((d-1)*u*b + u*s + (u+t₀)*e*v - β*q*(s+e*v)*s +
        (t-t₀-β*q*b)*(b-s))*D := by
  linear_combination β*q*D * hb

theorem linear_identity (a b h f β q D : ℝ) (hd : D = h-f+q*(a-b)) :
    a-b-β*D+β^2*q*D = (1-β*q)*(a-b-β*(h-f))+β^2*q^2*(a-b) := by
  rw [hd]; ring

theorem cubic_identity (a b h f q D : ℝ) (hd : D = h-f+q*(a-b)) :
    (h+q*a)^3 - (f+q*b)^3 = 3 * (h+q*a) * (f+q*b) * D + D^3 := by
  rw [hd]; ring

theorem current_identity (a b t s t₀ h f d e u v D β q j : ℝ)
    (hD : D = h-f+q*(a-b)) (hj : 2*j = a-b-(1-a*b)*tanh (β*D)) :
    2*j - (1-β*q)*(a-b-β*(h-f)) - β^3/3*((h+q*a)^3-(f+q*b)^3) -
      (β*(b*D)-β^3*q*h*D+β^2*q^2)*(a-t-d*u) -
      (β*((u+t₀-β*q*s)*D)-β^3*q*f*D-β^2*q^2)*(b-s-e*v) =
    β*((a*b-t*s-β*q)*D - b*D*(a-t-d*u) - (u+t₀-β*q*s)*D*(b-s-e*v)) +
      (1-a*b)*(β*D-tanh (β*D)) + β*(t*s-β^2*h*f)*D -
      β^3*(q*a*(f-h)+q*b*(h-f)+q^2*a*b+q*h*(t+d*u)+q*f*(s+e*v))*D -
      β^3/3*D^3 + β^2*q^2*(t-s+(d*u-e*v)) := by
  rw [hj, cubic_identity a b h f q D hD]
  linear_combination linear_identity a b h f β q D hD

variable {a b t s t₀ h f d e u v D β q r w : ℝ}

theorem neighbor_taylor (hb : |b| ≤ 1) (hβ : |β| ≤ 2)
    (hh : |h| ≤ r) (hq : |q| ≤ r) (hq2 : |q| ≤ r^2) :
    |tanh (β*h) - tanh (β*(h-q*b)) - β*q*b| ≤ 32*r^4 := by
  have he : β*h - β*(h-q*b) = β*q*b := by ring
  have ht := tanh_linear_error (β*h) (β*(h-q*b))
  rw [he] at ht
  have h1 : max |β*h| |β*(h-q*b)| ≤ 4*r := max_le
    ((abs_prod_bound hβ hh).trans (by linarith [abs_nonneg h]))
    ((abs_prod_bound hβ (abs_diff_bound hh (abs_prod_bound hq hb))).trans (by linarith))
  have h2 := abs_prod_bound (abs_prod_bound hβ hq2) hb
  apply ht.trans
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) h2 (abs_nonneg _)
    (sq_nonneg _)).trans (le_of_eq (by ring))

theorem thermal_product (hβ : |β| ≤ 2) (hh : |h| ≤ r) (hf : |f| ≤ r) :
    |tanh (β*h)*tanh (β*f) - β^2*h*f| ≤ 32*r^4 := by
  have he (z : ℝ) (hz : |z| ≤ r) :
      |tanh (β*z)-β*z| ≤ (2*r)^3 :=
    (tanh_cubic _).trans (pow_le_pow_left₀ (abs_nonneg _) (abs_prod_bound hβ hz) _)
  rw [show tanh (β*h)*tanh (β*f) - β^2*h*f =
    (tanh (β*h)-β*h)*tanh (β*f) + β*h*(tanh (β*f)-β*f) by ring]
  exact (abs_sum_bound (abs_prod_bound (he h hh) ((tanh_abs _).trans (abs_prod_bound hβ hf)))
    (abs_prod_bound (abs_prod_bound hβ hh) (he f hf))).trans (le_of_eq (by ring))

theorem pair_bound (hb : |b| ≤ 1) (hb2 : b^2 = 1) (hβ : |β| ≤ 2)
    (hq : |q| ≤ r^2) (hs : |s| ≤ 2*r) (ht₀ : |t₀| ≤ 4*r)
    (hd : |d-1| ≤ 2*r) (he : |e| ≤ 2) (hη : |b-s| ≤ 2)
    (hu : |u| ≤ r*w) (hv : |v| ≤ r*w) (hw : w ≤ 1)
    (hD : |D| ≤ r^2) (hR : |t-t₀-β*q*b| ≤ 32*r^4) (a : ℝ) :
    |(a*b-t*s-β*q)*D - b*D*(a-t-d*u) - (u+t₀-β*q*s)*D*(b-s-e*v)| ≤
      14*r^4*w + 80*r^6 := by
  have hr : 0 ≤ r := by linarith [abs_nonneg s]
  have hu' := hu.trans (mul_le_of_le_one_right hr hw)
  have hv' := hv.trans (mul_le_of_le_one_right hr hw)
  have h₁ := abs_prod_bound (abs_prod_bound hd hu) hb
  have h₂ := abs_prod_bound hu hs
  have h₃ := abs_prod_bound (abs_prod_bound (abs_sum_bound hu' ht₀) he) hv
  have h₄ := abs_prod_bound (abs_prod_bound (abs_prod_bound hβ hq)
    (abs_sum_bound hs (abs_prod_bound he hv'))) hs
  have h₅ := abs_prod_bound hR hη
  rw [pair_identity _ _ _ _ _ _ _ _ _ _ _ _ hb2]
  exact (abs_prod_bound (abs_sum_bound
    (abs_diff_bound (abs_sum_bound (abs_sum_bound h₁ h₂) h₃) h₄) h₅) hD).trans
    (le_of_eq (by ring))

theorem current_bound {j : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hβ : |β| ≤ 2)
    (hq : |q| ≤ r^2) (hh : |h| ≤ r) (hf : |f| ≤ r)
    (ht : |t| ≤ 2*r) (hs : |s| ≤ 2*r) (hd : |d| ≤ 2) (he : |e| ≤ 2)
    (hu : |u| ≤ r*w) (hv : |v| ≤ r*w) (hw : w ≤ 1)
    (hD : |D| ≤ r^2) (hDef : D = h-f+q*(a-b))
    (hj : 2*j = a-b-(1-a*b)*tanh (β*D))
    (hts : |t-s| ≤ 2*|h-f|) (htp : |t*s-β^2*h*f| ≤ 32*r^4)
    (hpair : |(a*b-t*s-β*q)*D - b*D*(a-t-d*u) - (u+t₀-β*q*s)*D*(b-s-e*v)| ≤
      14*r^4*w + 80*r^6) :
    |2*j - (1-β*q)*(a-b-β*(h-f)) - β^3/3*((h+q*a)^3-(f+q*b)^3) -
      (β*(b*D)-β^3*q*h*D+β^2*q^2)*(a-t-d*u) -
      (β*((u+t₀-β*q*s)*D)-β^3*q*f*D-β^2*q^2)*(b-s-e*v)| ≤
      28*r^4*w + 16*r^5*w + 400*r^6 := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hh
  have hu' := hu.trans (mul_le_of_le_one_right hr hw)
  have hv' := hv.trans (mul_le_of_le_one_right hr hw)
  have hdiff : |h-f| ≤ 3*r^2 := by
    rw [show h-f = D - q*(a-b) by rw [hDef]; ring]
    exact (abs_diff_bound hD (abs_prod_bound hq (abs_diff_bound ha hb))).trans
      (le_of_eq (by ring))
  have h₁ := abs_prod_bound hβ hpair
  have h₂ := abs_prod_bound (abs_diff_bound (show |(1:ℝ)| ≤ 1 by simp) (abs_prod_bound ha hb))
    (show |β*D-tanh (β*D)| ≤ (2*r^2)^3 by
      rw [abs_sub_comm]
      exact (tanh_cubic _).trans (pow_le_pow_left₀ (abs_nonneg _) (abs_prod_bound hβ hD) _))
  have h₃ := abs_prod_bound (abs_prod_bound hβ htp) hD
  have h₄a := abs_prod_bound (abs_prod_bound hq ha)
    (show |f-h| ≤ 3*r^2 by rw [abs_sub_comm]; exact hdiff)
  have h₄b := abs_prod_bound (abs_prod_bound hq hb) hdiff
  have h₄c := abs_prod_bound (abs_prod_bound (abs_pow_bound hq 2) ha) hb
  have h₄d := abs_prod_bound (abs_prod_bound hq hh) (abs_sum_bound ht (abs_prod_bound hd hu'))
  have h₄e := abs_prod_bound (abs_prod_bound hq hf) (abs_sum_bound hs (abs_prod_bound he hv'))
  have h₄ := abs_prod_bound (abs_prod_bound (abs_pow_bound hβ 3)
    (abs_sum_bound (abs_sum_bound (abs_sum_bound (abs_sum_bound h₄a h₄b) h₄c) h₄d) h₄e)) hD
  have h₅ := abs_prod_bound (show |β^3/3| ≤ 2^3/3 by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact div_le_div_of_nonneg_right (abs_pow_bound hβ 3) (by norm_num)) (abs_pow_bound hD 3)
  have h₆ := abs_prod_bound (abs_prod_bound (abs_pow_bound hβ 2) (abs_pow_bound hq 2))
    (abs_sum_bound (hts.trans (mul_le_mul_of_nonneg_left hdiff (by norm_num)))
      (abs_diff_bound (abs_prod_bound hd hu) (abs_prod_bound he hv)))
  rw [current_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hDef hj]
  exact (abs_sum_bound (abs_diff_bound (abs_diff_bound
    (abs_sum_bound (abs_sum_bound h₁ h₂) h₃) h₄) h₅) h₆).trans
    (by linarith only [show 0 ≤ r^6 by positivity])

end Contact
end Kawasaki

