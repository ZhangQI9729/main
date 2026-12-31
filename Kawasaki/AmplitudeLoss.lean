import Kawasaki.DriftSize

/-! Multiplication by the critical amplitude absorbs every fixed
power of the random size. This gives true expectation estimates, even
though the unscaled sup norms have logarithmic growth. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}

theorem Rough.magnitude_mom (h : Rough K β Q δ m B D r P) (p : ℕ) :
    Upper P (fun w => magnitudeAt K δ w^p) (roughCost D r B p * width N^(p+p)) := by
  apply Upper.of_integral (h.int ((magnitude_cont K δ).pow p))
  simp only [magnitudeAt,mul_pow,integral_const_mul,pow_add]
  have ht := zero_le_one.trans (width_one N)
  exact (mul_le_mul_of_nonneg_left (h.estimate p) (pow_nonneg ht p)).trans_eq (by ring)

namespace Ensemble
variable (S : Ensemble)

def sizeAt (n : ℕ) := magnitudeAt (S.K n) (S.δ n)

theorem loss (p : ℕ) : Fading atTop S.P (fun n w => S.δ n * S.sizeAt n w^p) := by
  intro q hq ε hε
  have h := (scaled_log S.hn (by norm_num : (0:ℝ) < 1/2) S.d (p*q+p*q)).const_mul
    (roughCost S.D S.r S.B (p*q))
  rw [mul_zero] at h
  filter_upwards [S.scales,S.laws,h.eventually (ge_mem_nhds hε)] with n a h' he
  apply (((h'.magnitude_mom (p*q)).scale a.hd.le)).mono _ (by rw [mul_left_comm]; exact he)
  refine ae_of_all _ fun w => ?_
  have hx := zero_le_one.trans (size_one (S.K n) (S.δ n) w)
  have hd := a.hd
  simp only [sizeAt,abs_mul,abs_of_pos hd,abs_of_nonneg (pow_nonneg hx _),mul_pow,pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hd.le a.unit hq.ne') (by positivity)

end Ensemble

theorem size_error (a : Critical K β Q δ m c B D r C) (hm : mag σ = m) (x : Grid N) :
    |Q/δ*K.auxError β σ x| ≤ 4*rateCost*δ := by
  rw [abs_mul,abs_of_pos (div_pos a.hQ a.hd)]
  apply (mul_le_mul_of_nonneg_left (K.auxError_bound β σ a.temp (a.spin hm) x)
    (div_pos a.hQ a.hd).le).trans
  have hd := a.hd
  have hn : (0:ℝ) < Fintype.card (Grid N) := by positivity
  rw [a.hq]
  exact le_of_eq (by field_simp)

theorem cube_cost {x y t : ℝ} (hx : |x| ≤ t) (hy : |y| ≤ t) :
    |x^3-y^3| ≤ |x-y| * (3*t^2) := by
  have ht := (abs_nonneg _).trans hx
  rw [show x^3-y^3 = (x-y)*(x^2+x*y+y^2) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul,abs_pow,abs_pow]
  linarith [pow_le_pow_left₀ (abs_nonneg _) hx 2, pow_le_pow_left₀ (abs_nonneg _) hy 2,
    mul_le_mul hx hy (abs_nonneg _) ht]

theorem tanh_cost {x y t A L : ℝ} (hx : |x| ≤ A*t)
    (hy : |y| ≤ A*t) (he : |x-y| ≤ L*t^3) :
    |tanh x - x + y^3/3| ≤ (2*A^5 + L*A^2)*t^5 := by
  rw [show tanh x - x + y^3/3 = (tanh x-x+x^3/3) - (x^3-y^3)/3 by ring]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  apply le_trans (add_le_add ((tanh_quintic _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hx 5) (by norm_num)))
    (div_le_div_of_nonneg_right ((cube_cost hx hy).trans
      (mul_le_mul_of_nonneg_right he (by positivity))) (by norm_num : (0:ℝ) ≤ 3)))
  exact le_of_eq (by ring)

end Kawasaki.Auxiliary
