import Kawasaki.AuxBalance

/-! §3. Logarithmic cancellation in the Metropolis--Hastings ratio. -/
open Real Finset
noncomputable section
namespace Kawasaki

theorem log_lip_floor {d u v : ℝ} (hd : 0 < d) (hu : d ≤ u) (hv : d ≤ v) :
    |log u-log v| ≤ |u-v|/d := by
  have H (a b : ℝ) (ha : d ≤ a) (hb : d ≤ b) : log a-log b ≤ |a-b|/d := by
    have ha' := hd.trans_le ha
    have hb' := hd.trans_le hb
    rw [← log_div ha'.ne' hb'.ne']
    apply (log_le_sub_one_of_pos (div_pos ha' hb')).trans
    rw [div_sub_one hb'.ne']
    exact div_le_div₀ (abs_nonneg _) (le_abs_self _) hd hb
  refine abs_le.mpr ⟨?_,H u v hu hv⟩
  rw [neg_le,neg_sub,abs_sub_comm]
  exact H v u hv hu

theorem min_log_loss {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u - min u v ≤ u * |log u-log v| := by
  rcases le_total u v with h|h
  · rw [min_eq_left h,sub_self]; exact mul_nonneg hu.le (abs_nonneg _)
  rw [min_eq_right h]
  have he := log_le_sub_one_of_pos (div_pos hv hu)
  rw [log_div hv.ne' hu.ne',div_sub_one hu.ne',le_div_iff₀ hu] at he
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (log u-log v)) hu.le]

def logCost : ℝ := 8+(8+2*chemCost+massCost)/auxFloor
theorem logCost_pos : 0 < logCost := by
  have := auxFloor_pos
  have := massCost_pos
  have := chemCost_pos
  unfold logCost
  positivity

namespace Kac
variable {I : Type*} [Fintype I] [Nonempty I] (k : Kac I) (β : ℝ) (σ : Config I) (x y : I)

theorem log_odds :
    log (k.auxProb β σ x 1) - log (k.auxProb β σ x (-1)) = 2*k.auxArgument β σ x := by
  rw [← log_div (k.auxProb_bounds β σ x (by norm_num)).1.ne'
    (k.auxProb_bounds β σ x (by norm_num)).1.ne',auxProb,auxProb,one_mul,neg_one_mul,
    ← sub_eq_add_neg,div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  have h := atanh_tanh (k.auxArgument β σ x)
  unfold atanh at h
  unfold auxTarget
  linarith

theorem proposal_log (hx : σ x = true) (hy : σ y = false) :
    log (k.proposal β σ x y) =
      log (k.auxProb β σ x (-1)) + log (k.auxProb β σ y 1) - log (k.auxMass β σ) := by
  simp only [proposal,auxSend,auxRecv,hx,hy,Bool.false_eq_true,if_true,if_false]
  have ha := (k.auxProb_bounds β σ x (s := -1) (by norm_num)).1.ne'
  have hb := (k.auxProb_bounds β σ y (s := 1) (by norm_num)).1.ne'
  rw [log_div (mul_ne_zero ha hb) (k.auxMass_pos β σ).ne',log_mul ha hb]

variable [DecidableEq I]

theorem auxMass_log_diff (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) :
    |log (k.auxMass β (exch x y σ))-log (k.auxMass β σ)| ≤
      massCost / Fintype.card I / auxFloor := by
  have ht : |spinMean (exch x y σ)| ≤ 1/2 := by rwa [spinMean_exch]
  have hp : 0 < (Fintype.card I:ℝ)*auxFloor := mul_pos (by positivity) auxFloor_pos
  rw [← div_mul_eq_div_div]
  exact (log_lip_floor hp (k.auxMass_bounds β _ hβ ht).1 (k.auxMass_bounds β _ hβ hσ).1).trans
    (div_le_div_of_nonneg_right (k.auxMass_variation β σ hβ hσ x y) hp.le)

theorem auxProb_log_diff (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2)
    {z : I} (hz : z = x ∨ z = y) {s : ℝ} (hs : |s| = 1) :
    |log (k.auxProb β (exch x y σ) z s)-log (k.auxProb β σ z s)| ≤
      (4*k.K x y+chemCost/Fintype.card I)/auxFloor := by
  have ht : |spinMean (exch x y σ)| ≤ 1/2 := by rwa [spinMean_exch]
  have hd : auxFloor ≤ 2*auxFloor := by linarith [auxFloor_pos]
  apply (log_lip_floor auxFloor_pos (hd.trans (k.auxProb_lower β _ hβ ht z hs))
    (hd.trans (k.auxProb_lower β _ hβ hσ z hs))).trans
  apply div_le_div_of_nonneg_right _ auxFloor_pos.le
  rw [auxProb,auxProb,← sub_div,add_sub_add_left_eq_sub,← mul_sub,abs_div,abs_mul,hs,one_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := k.auxTarget_endpoint β σ x y hβ hσ hz
  linarith [abs_nonneg (k.auxTarget β (exch x y σ) z - k.auxTarget β σ z)]

theorem proposal_log_ratio (hx : σ x = true) (hy : σ y = false) :
    log (k.proposal β σ x y) - log (k.reverseProposal β σ x y) =
      4*β*k.K x y - (log (k.auxProb β (exch x y σ) x 1)-log (k.auxProb β σ x 1)) -
      (log (k.auxProb β (exch x y σ) y (-1))-log (k.auxProb β σ y (-1))) +
      (log (k.auxMass β (exch x y σ))-log (k.auxMass β σ)) := by
  have hu : exch x y σ y = true := by simp [exch,hx]
  have hv : exch x y σ x = false := by simp [exch,hy]
  rw [reverseProposal,log_mul (exp_pos _).ne' (k.proposal_pos β _ y x hu hv).ne',
    log_exp,k.proposal_log β σ x y hx hy,k.proposal_log β _ y x hu hv,k.energy_exch,corrected,
    show spin σ x = 1 by simp [spin,hx],show spin σ y = -1 by simp [spin,hy]]
  have hx' := k.log_odds β σ x
  have hy' := k.log_odds β σ y
  unfold auxArgument at hx' hy'
  linear_combination hy' - hx'

theorem proposal_log_bound (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2)
    (hx : σ x = true) (hy : σ y = false) :
    |log (k.proposal β σ x y) - log (k.reverseProposal β σ x y)| ≤
      logCost*(k.K x y + 1/Fintype.card I) := by
  have h0 : |4*β*k.K x y| ≤ 8*k.K x y := by
    rw [abs_mul,abs_mul,abs_of_nonneg (k.nonneg _ _),abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact mul_le_mul_of_nonneg_right (by linarith) (k.nonneg x y)
  have h1 := k.auxProb_log_diff β σ x y hβ hσ (.inl rfl) (s := 1) (by norm_num)
  have h2 := k.auxProb_log_diff β σ x y hβ hσ (.inr rfl) (s := -1) (by norm_num)
  have h3 := k.auxMass_log_diff β σ x y hβ hσ
  rw [k.proposal_log_ratio β σ x y hx hy]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add h0 h1)) h2)) h3).trans
  have hd := auxFloor_pos
  have hc := chemCost_pos
  have hm := massCost_pos
  have hn : (0:ℝ) < Fintype.card I := by positivity
  have hk := k.nonneg x y
  unfold logCost
  field_simp
  linarith [mul_nonneg (mul_nonneg hc.le hk) hn.le,mul_nonneg (mul_nonneg hm.le hk) hn.le]

end Kac
end Kawasaki
