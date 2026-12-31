import Kawasaki.TimeGridMoment

/-! Balance polynomial time-increment costs against a chosen spatial covariance gain. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.TimeGrid
variable {T : ℝ} {K j n i p r L : ℕ} {E : Type} [NormedAddCommGroup E]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → C(Window T,E)}
    {hT : 0 < T} {A B : ℝ}

theorem balance (hT : 0 < T) (hp : 3 ≤ p) (hr : 2*L+4 ≤ r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    2*x^r*(A*y/x^(2*r)) + 32*x^r*(B*x^(L*p))*(T/x^r)^p*2 ≤
      (2*A+64*B*T^p)*y/(x^2) := by
  have hx' := zero_lt_one.trans_le hx
  have hy' := zero_le_one.trans hy
  have he : r+L*p+2 ≤ r*p := by
    have h : 4 ≤ r := by omega
    nlinarith [Nat.mul_le_mul_right p hr, Nat.mul_le_mul_right L (show 2 ≤ p by omega),
      Nat.mul_le_mul_right (p-1) hr, Nat.mul_le_mul_right r hp]
  rw [le_div_iff₀ (by positivity),add_mul,add_mul]
  apply add_le_add
  · rw [show 2*x^r*(A*y/x^(2*r))*x^2 = (2*A*y)*x^(r+2)/x^(2*r) by rw [pow_add]; ring]
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) (by positivity)
  rw [show 32*x^r*(B*x^(L*p))*(T/x^r)^p*2*x^2 =
    (64*B*T^p)*x^(r+L*p+2)/x^(r*p) by
      rw [div_pow,pow_mul x r p,pow_add,pow_add]
      ring]
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx he) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hy) (by positivity))

def gridSize (n r : ℕ) := (2^n)^r

theorem balanced (hT : 0 < T) (hp : 3 ≤ p) (hr : 2*L+4 ≤ r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : AEStronglyMeasurable F P)
    (hu : ∀ t, Integrable (fun w => ‖F w t‖^(2*p)) P ∧
      (∫ w, ‖F w t‖^(2*p) ∂P) ≤ A * ((n:ℝ)+1)^(2*(2*p)) / ((2:ℝ)^n)^(2*r))
    (hv : ∀ s t : Window T, s.val ≤ t.val →
      Integrable (fun w => ‖F w t - F w s‖^(2*p)) P ∧
      (∫ w, ‖F w t - F w s‖^(2*p) ∂P) ≤ (B*((2:ℝ)^n)^(L*p))*(t.val-s.val)^p) :
    (∫ w, ‖F w‖^(2*p) ∂P) ≤
      (3^(2*p)*(2*A+64*B*T^p))*((n:ℝ)+1)^(2*(2*p))*((4:ℝ)⁻¹)^n := by
  have hK : 0 < gridSize n r := by unfold gridSize; positivity
  have hh := (sup_moment hT hK hp (by positivity) (by positivity) hm hu hv).2
  simp only [gridSize,Nat.cast_pow,Nat.cast_ofNat] at hh
  apply hh.trans
  have he := balance hT hp hr hA hB (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n))
    (one_le_pow₀ (show 1 ≤ (n:ℝ)+1 by simp) (n := 2*(2*p)))
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [← pow_mul (2:ℝ) n 2,Nat.mul_comm n 2,pow_mul (2:ℝ) 2 n,
    show (2:ℝ)^2 = 4 by norm_num,inv_pow]
  ring

end Kawasaki.TimeGrid

