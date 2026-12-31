import Kawasaki.RefreshEstimate

/-! A polynomial number of steps suffices for the deterministic
transient. The exceptional set may be made arbitrarily polynomially
small by increasing the logarithmic threshold. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}

variable {a b d c B q u x : ℝ} {p n : ℕ}

def stepSize (N : ℕ) := auxFloor / (4*Fintype.card (Grid N))
def horizon (N : ℕ) := (Fintype.card (Grid N))^5

theorem step_bounds (N : ℕ) : 0 < stepSize N ∧ stepSize N ≤ 1/4 ∧
    stepSize N * Fintype.card (Grid N) ≤ auxFloor := by
  have hn : (1:ℝ) ≤ Fintype.card (Grid N) := by exact_mod_cast Fintype.card_pos
  have hn' := zero_lt_one.trans_le hn
  have ha : auxFloor ≤ 1 := by
    unfold auxFloor; linarith [(abs_lt.mp (abs_tanh_lt_one 5)).1]
  have h0 := auxFloor_pos
  unfold stepSize
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith),?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [mul_pos h0 hn']

theorem transient (_hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    (1-x)^n * (1+n*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hx') _)
    linarith [mul_nonneg (show (0:ℝ) ≤ n+1 by positivity) (sq_nonneg x)]

theorem transient_bound (hc : 0 < c) (hc' : c ≤ Q)
    (hQ : Q = Fintype.card (Grid N)*δ^2) (h1 : 1 ≤ Q) (hd' : 0 < δ)
    (hn : 16/(auxFloor*c) ≤ Fintype.card (Grid N)) :
    (1-stepSize N*(c/Q))^(horizon N) * (4*Fintype.card (Grid N)) ≤ δ^2 := by
  have hp := zero_lt_one.trans_le h1
  have hA := auxFloor_pos
  have hx := (step_bounds N).1
  have ht := ((step_bounds N).2.1.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  have hb := transient (by positivity : 0 ≤ stepSize N * (c/Q))
    (mul_le_one₀ ht (by positivity) ((div_le_one hp).mpr hc')) (horizon N)
  apply le_trans _ ((mul_le_mul_of_nonneg_right hb (sq_nonneg δ)).trans_eq (_root_.one_mul _))
  rw [mul_assoc]
  have hX := sub_nonneg.mpr (mul_le_one₀ ht (by positivity) ((div_le_one hp).mpr hc'))
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hX _)
  have hn' : (0:ℝ) < Fintype.card (Grid N) := by positivity
  have he : (horizon N:ℝ)*(stepSize N*(c/Q))*δ^2 =
      Fintype.card (Grid N)^3*(auxFloor*c/4:ℝ) := by
    rw [horizon,Nat.cast_pow,stepSize,hQ]
    field_simp
  have hn'' : (1:ℝ) ≤ Fintype.card (Grid N) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ (by positivity)] at hn
  rw [add_mul,he]
  have hu := mul_le_mul_of_nonneg_left hn (sq_nonneg (Fintype.card (Grid N):ℝ))
  linarith [sq_nonneg δ,le_self_pow₀ hn'' (by decide : (2:ℕ) ≠ 0)]

end Kawasaki.Refresh
