import Kawasaki.AuxVariation

/-! §3. Mass balance and normalization of the auxiliary proposal. -/
open Real Finset
noncomputable section
namespace Kawasaki

def auxFloor : ℝ := (1 - tanh 5)/4
theorem auxFloor_pos : 0 < auxFloor := by
  unfold auxFloor
  linarith [(le_abs_self _).trans_lt (abs_tanh_lt_one 5)]

def massCost : ℝ := 3 + chemCost/4
theorem massCost_pos : 0 < massCost := by unfold massCost; linarith [chemCost_pos]

namespace Kac
variable {I : Type*} [Fintype I] [Nonempty I] (k : Kac I) (β : ℝ) (σ : Config I)

def auxProb (x : I) (s : ℝ) := (1+s*k.auxTarget β σ x)/2
def auxSend (x : I) := if σ x then k.auxProb β σ x (-1) else 0
def auxRecv (x : I) := if σ x then 0 else k.auxProb β σ x 1
def auxMass := (∑ x, (1-spin σ x*k.auxTarget β σ x))/4
def proposal (x y : I) := k.auxSend β σ x * k.auxRecv β σ y / k.auxMass β σ

theorem auxTarget_abs (x : I) : |k.auxTarget β σ x| < 1 := abs_tanh_lt_one _

theorem auxTarget_bound (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) (x : I) :
    |k.auxTarget β σ x| ≤ tanh 5 := by
  have h := abs_le.mp (k.auxArgument_bound β σ hβ hσ x)
  unfold auxTarget
  exact abs_le.mpr ⟨by rw [← tanh_neg]; exact tanh_strict.monotone h.1,tanh_strict.monotone h.2⟩

theorem auxProb_bounds (x : I) {s : ℝ} (hs : |s| = 1) :
    0 < k.auxProb β σ x s ∧ k.auxProb β σ x s < 1 := by
  have he : |s*k.auxTarget β σ x| < 1 := by
    rw [abs_mul,hs,one_mul]; exact k.auxTarget_abs _ _ _
  unfold auxProb
  constructor <;> linarith [(abs_lt.mp he).1,(abs_lt.mp he).2]

theorem auxProb_lower (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2)
    (x : I) {s : ℝ} (hs : |s| = 1) : 2*auxFloor ≤ k.auxProb β σ x s := by
  have he : |s*k.auxTarget β σ x| ≤ tanh 5 := by
    rw [abs_mul,hs,one_mul]; exact k.auxTarget_bound _ _ hβ hσ _
  unfold auxProb auxFloor
  linarith [(abs_le.mp he).1]

theorem auxMass_pos : 0 < k.auxMass β σ := by
  apply div_pos _ (by norm_num)
  apply sum_pos _ univ_nonempty
  intro i _
  apply sub_pos.mpr
  apply (le_abs_self _).trans_lt
  rw [abs_mul,spin_abs,one_mul]
  exact k.auxTarget_abs _ _ _

theorem auxMass_bounds (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) :
    Fintype.card I * auxFloor ≤ k.auxMass β σ ∧ k.auxMass β σ ≤ Fintype.card I := by
  have he (x : I) : |spin σ x * k.auxTarget β σ x| ≤ tanh 5 := by
    rw [abs_mul,spin_abs,one_mul]; exact k.auxTarget_bound _ _ hβ hσ _
  constructor
  · unfold auxMass
    rw [le_div_iff₀ (by norm_num),mul_assoc]
    have h (x : I) : auxFloor * 4 ≤ 1-spin σ x*k.auxTarget β σ x := by
      unfold auxFloor; linarith [(abs_le.mp (he x)).2]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => h i)
  · unfold auxMass
    rw [div_le_iff₀ (by norm_num)]
    have h (x : I) : 1-spin σ x*k.auxTarget β σ x ≤ 4 := by
      linarith [(abs_le.mp (he x)).1,(le_abs_self _).trans_lt (abs_tanh_lt_one 5)]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => h i)

theorem auxSend_sub (x : I) :
    k.auxSend β σ x - k.auxRecv β σ x = (spin σ x - k.auxTarget β σ x)/2 := by
  cases h : σ x <;> simp [auxSend,auxRecv,auxProb,spin,h] <;> ring

theorem auxSend_add (x : I) :
    k.auxSend β σ x + k.auxRecv β σ x = (1-spin σ x * k.auxTarget β σ x)/2 := by
  cases h : σ x <;> simp [auxSend,auxRecv,auxProb,spin,h]
  ring

theorem auxMass_eq (hσ : |spinMean σ| < 1) :
    (∑ x, k.auxSend β σ x) = k.auxMass β σ ∧ (∑ x, k.auxRecv β σ x) = k.auxMass β σ := by
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => k.auxSend_sub β σ i)
  have ha := sum_congr (s₁ := univ) rfl (fun i _ => k.auxSend_add β σ i)
  rw [sum_sub_distrib,← sum_div,sum_sub_distrib,k.auxTarget_sum β σ hσ] at hs
  rw [sum_add_distrib,← sum_div] at ha
  unfold auxMass
  constructor <;> linarith

theorem proposal_nonneg (x y : I) : 0 ≤ k.proposal β σ x y := by
  apply div_nonneg _ (k.auxMass_pos β σ).le
  unfold auxSend auxRecv
  exact mul_nonneg (ite_nonneg (k.auxProb_bounds β σ x (by norm_num)).1.le le_rfl)
    (ite_nonneg le_rfl (k.auxProb_bounds β σ y (by norm_num)).1.le)

theorem proposal_bound (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) (x y : I) :
    k.proposal β σ x y ≤ 1/(Fintype.card I*auxFloor) := by
  unfold proposal
  apply div_le_div₀ zero_le_one _ (mul_pos (by positivity) auxFloor_pos)
    (k.auxMass_bounds β σ hβ hσ).1
  by_cases hx : σ x = true
  · by_cases hy : σ y = true
    · simp [auxRecv,hy]
    simp only [auxSend,auxRecv,hx,hy,if_true]
    exact mul_le_one₀ (k.auxProb_bounds β σ x (by norm_num)).2.le
      (k.auxProb_bounds β σ y (by norm_num)).1.le (k.auxProb_bounds β σ y (by norm_num)).2.le
  · simp [auxSend,hx]

theorem proposal_rows (hσ : |spinMean σ| < 1) (x : I) :
    (∑ y, k.proposal β σ x y) = k.auxSend β σ x := by
  unfold proposal
  rw [← sum_div,← mul_sum,(k.auxMass_eq β σ hσ).2,mul_div_cancel_right₀ _ (k.auxMass_pos _ _).ne']

theorem proposal_cols (hσ : |spinMean σ| < 1) (y : I) :
    (∑ x, k.proposal β σ x y) = k.auxRecv β σ y := by
  unfold proposal
  rw [← sum_div,← sum_mul,(k.auxMass_eq β σ hσ).1,mul_div_cancel_left₀ _ (k.auxMass_pos _ _).ne']

variable [DecidableEq I]

theorem auxMass_variation (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) (x y : I) :
    |k.auxMass β (exch x y σ) - k.auxMass β σ| ≤ massCost := by
  let τ := exch x y σ
  let f := k.auxTarget β σ
  let g := k.auxTarget β τ
  have h1 : |(∑ z, spin τ z*g z) - (∑ z, spin τ z*f z)| ≤ 8+chemCost := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    simp only [← mul_sub,abs_mul,spin_abs,one_mul]
    exact k.auxTarget_variation β σ x y hβ hσ
  have h2 : |(∑ z, spin τ z*f z) - (∑ z, spin σ z*f z)| ≤ 4 := by
    rw [exchange_linear,abs_mul]
    have h : |f y-f x| ≤ 2 := (abs_sub _ _).trans
      (by unfold f; linarith [k.auxTarget_abs β σ x,k.auxTarget_abs β σ y])
    exact (mul_le_mul (spin_diff_le _ _ _) h (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h3 := (abs_sub_le _ _ _).trans (add_le_add h1 h2)
  unfold auxMass massCost
  rw [← sub_div,sum_sub_distrib,sum_sub_distrib,sub_sub_sub_cancel_left,abs_div,abs_sub_comm]
  rw [abs_of_pos (by norm_num : (0:ℝ)<4)]
  change |(∑ z, spin τ z*g z) - (∑ z, spin σ z*f z)|/4 ≤ _
  linarith

end Kac
end Kawasaki
