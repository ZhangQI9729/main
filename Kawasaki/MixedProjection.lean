import Kawasaki.PowerDuality

/-! Projection in e:mixed is part of the energy estimate. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
variable {u v b L : ℝ}
variable {A : ℝ}

theorem Mixed.projected (h : Mixed ρ p L A) (hA : 0 < A)
    (hN : 16 ≤ N) (hy : PowerCap y p L b) (hj : j ≤ 2) (z : Grid N → ℝ) :
    |testCov (y^(p-1)) (y^j*z)| ≤
      3*A * gn ρ (-(gain p/2)) z * b^(degree p-1) := by
  have hp := hy.hp
  have he := h N hN y b hy (p-1+j) (by omega) z
  have hf := h N hN y b hy j (by omega) z
  have hv := (av_power_abs y (p-1)).trans (hy.moment (by omega))
  have hn := gn_pos ρ (-(gain p/2)) z
  have hb := hy.pos
  have hu : exponent p (p-1+j) ≤ degree p-1 := by
    have := exponent_lt hp (show p-1+j ≤ p+1 by omega)
    omega
  have ht : av (fun i => (y^(p-1)) i * (y^j*z) i) =
      av (fun i => (y^(p-1+j)) i*z i) := by
    simp only [pow_add,Pi.mul_apply,mul_assoc]
  rw [testCov,ht]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  apply (add_le_add he (mul_le_mul hv hf (abs_nonneg _) (by positivity))).trans
  have ha : 2*p*(p-1) + exponent p j = exponent p (p-1+j) := by unfold exponent; ring
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy.hb hu)
    (by positivity : 0 ≤ 3*A * gn ρ (-(gain p/2)) z))
  rw [show b^(exponent p (p-1+j)) = b^(2*p*(p-1)) * b^(exponent p j)
    by rw [← pow_add,ha]]
  exact le_of_eq (by ring)

theorem testCov_scale (t : ℝ) (f g : Grid N → ℝ) :
    testCov f (fun i => t*g i) = t * testCov f g := by
  simp only [testCov,mul_left_comm (f _) t,av_mul]
  ring

theorem testCov_add (f g y : Grid N → ℝ) :
    testCov f (fun i => g i + y i) = testCov f g + testCov f y := by
  simp only [testCov,mul_add,av_add]; ring

theorem testCov_sub (f g y : Grid N → ℝ) :
    testCov f (fun i => g i - y i) = testCov f g - testCov f y := by
  simp only [testCov,mul_sub,av_sub]; ring

theorem testCov_const (f : Grid N → ℝ) (t : ℝ) :
    testCov f (fun _ => t) = 0 := by rw [testCov,av_const,av_right,sub_self]

theorem testCov_bound (hf : ∀ i, |f i| ≤ R) (hg : ∀ i, |g i| ≤ T)
    (hR : 0 ≤ R) : |testCov f g| ≤ 2*R*T := by
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have hx := (av_abs (fun i => f i*g i)).trans (av_le fun i => by
    rw [abs_mul]; exact mul_le_mul (hf i) (hg i) (abs_nonneg _) hR)
  exact (add_le_add hx (mul_le_mul ((av_abs f).trans (av_le hf))
    ((av_abs g).trans (av_le hg)) (abs_nonneg _) hR)).trans_eq (by ring)

theorem testCov_center (f : Grid N → ℝ) (hg : ∑ i, g i = 0) :
    testCov f g = av (fun i => f i * g i) := by
  have he : av g = 0 := by rw [av,hg,mul_zero]
  rw [testCov,he,mul_zero,sub_zero]

end Kawasaki.Auxiliary
