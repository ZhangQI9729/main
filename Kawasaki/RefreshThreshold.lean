import Kawasaki.RefreshHorizon

/-! The logarithmic threshold absorbs any prescribed moment order.
Here n denotes the number of sites, so log n = 2 |log ε|. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}

variable {a b d c B W : ℝ} {p : ℕ}
def width (N : ℕ) := 1+|log (mesh N)|
def multiplierCost (T : ℝ) (p : ℕ) := mgfCost*(8*T)+2*((p:ℝ)+7)

theorem width_one (N : ℕ) : 1 ≤ width N := le_add_of_nonneg_right (abs_nonneg _)

theorem width_log (N : ℕ) : log (Fintype.card (Grid N)) = 2*|log (mesh N)| := by
  rw [mesh_card,log_inv,log_pow,abs_of_nonpos (log_nonpos (mesh_pos N).le (mesh_le_one N))]
  push_cast
  ring

theorem exp_threshold (N p : ℕ) (T : ℝ) :
    exp (mgfCost*(8*T*width N)-multiplierCost T p * width N) ≤
      ((Fintype.card (Grid N):ℝ)^(p+7))⁻¹ := by
  have hn : 0 < (Fintype.card (Grid N):ℝ) := by positivity
  rw [← exp_log (by positivity : 0 < ((Fintype.card (Grid N):ℝ)^(p+7))⁻¹),
    exp_le_exp,log_inv,log_pow,width_log,multiplierCost,width]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) p]

theorem threshold (hA : 0 < A) (hd : 0 < δ)
    (h1 : 1 ≤ Fintype.card (Grid N)*δ^2) (h2 : δ ≤ 1)
    (ha : 2*A^p ≤ Fintype.card (Grid N)) (T : ℝ) :
    (A/δ)^p * ((horizon N:ℝ)*(2*Fintype.card (Grid N)*
      exp (mgfCost*(8*T*width N)-multiplierCost T p*width N))) ≤ 1 := by
  let n : ℝ := Fintype.card (Grid N)
  have hn : 0 < n := by unfold n; positivity
  have he : A/δ ≤ A*n := by
    rw [div_le_iff₀ hd,mul_assoc]
    apply le_mul_of_one_le_right hA.le
    apply h1.trans
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hd.le h2 (by decide : (2:ℕ) ≠ 0)) hn.le
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) he p)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_threshold N p T) (by positivity)) (by positivity))
      (by positivity) (by positivity)).trans
  rw [mul_pow,horizon,Nat.cast_pow,pow_add]
  change A^p*n^p*(n^5*(2*n*(n^p*n^7)⁻¹)) ≤ _
  field_simp
  rwa [mul_comm]

theorem atanh_le (h : |M| ≤ 1/2) : atanh |M| ≤ |M|/slopeMin 1 := by
  have ht : |M| < 1 := by linarith
  have h1 : tanh (atanh |M|) = |M| := tanh_atanh (by rwa [abs_abs])
  have hl := atanh_nonneg (abs_nonneg _) ht
  have hu : |atanh (|M|)| ≤ 1 := by
    rw [abs_of_nonneg hl]
    apply le_trans _ atanh_half
    apply tanh_strict.le_iff_le.mp
    rw [h1,tanh_atanh (by norm_num)]
    exact h
  have he := tanh_lower hu (by norm_num : |(0:ℝ)| ≤ 1)
  rwa [sub_zero,tanh_zero,sub_zero,h1,abs_abs,abs_of_nonneg hl,← le_div_iff₀' (slopeMin_pos 1)] at he

end Kawasaki.Refresh
