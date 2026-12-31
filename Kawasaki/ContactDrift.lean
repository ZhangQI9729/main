import Kawasaki.Oscillation

/-! Bound the difference of velocities at a first contact with a
scalar barrier. The spin-average constraint cancels in the increment. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
variable {B D r : ℝ}
variable {b : ℝ} {u v : Grid N}

def feedback (K : Kac (Grid N)) (β Q δ : ℝ) (σ : Config (Grid N)) (y : Grid N → ℝ)
    (x : Grid N) := Q*y x + force K β 1 Q δ σ x

theorem feedback_eq (K : Kac (Grid N)) (β Q : ℝ) (hd : 0 < δ) (σ : Config (Grid N))
    (y : Grid N → ℝ) (x : Grid N) :
    feedback K β Q δ σ y x = Q/δ*(K.auxTarget β σ x - spinMean σ -
      δ*fluct K δ σ y x + K.auxError β σ x) := by
  unfold feedback force fluct
  field_simp
  ring

theorem velocity_eq (K : Kac (Grid N)) (β Q δ : ℝ) (σ : Config (Grid N))
    (y : Grid N → ℝ) (x : Grid N) :
    velocity K β 1 Q δ σ y x = K.apply (feedback K β Q δ σ y) x - Q*y x := by
  simp only [velocity,Pi.add_apply,relax,feedback,Kac.apply,mul_add,sum_add_distrib,
    _root_.one_mul,mul_sub,mul_sum]
  simp_rw [mul_left_comm Q (K.K x _)]
  ring

theorem Scale.error (h : Scale K β θ Q δ m c B) (hm : mag σ = m) (x : Grid N) :
    |Q/δ*K.auxError β σ x| ≤ 4*rateCost := by
  rw [abs_mul,abs_of_pos (div_pos h.hQ h.hd)]
  apply (mul_le_mul_of_nonneg_left (K.auxError_bound β σ h.temp (h.spin hm) x)
    (div_pos h.hQ h.hd).le).trans
  have hd := h.hd
  have hn : (0:ℝ) < Fintype.card (Grid N) := by positivity
  rw [h.hq]
  apply le_trans _ (mul_le_of_le_one_right (show 0 ≤ 4*rateCost by
    have := rateCost_pos; positivity) h.unit)
  exact le_of_eq (by field_simp)

theorem Critical.feedback_diff (h : Critical K β Q δ m c B D r C)
    (hm : mag σ = m) (hb : threshold D r B*width N ≤ b) (hs : 16*‖fluct K δ σ y‖ ≤ b)
    (hc : δ*b ≤ 4) (hy : ∀ i j, y i-y j ≤ b) (i j : Grid N) :
    feedback K β Q δ σ y i - feedback K β Q δ σ y j ≤ Q*b - D*b^3/256 := by
  obtain ⟨hb',ht,he⟩ := h.loss hb
  have ha : K.auxArgument β σ i - K.auxArgument β σ j ≤
      β*(δ*b + δ*(fluct K δ σ y i - fluct K δ σ y j)) := by
    unfold Kac.auxArgument
    rw [add_sub_add_right_eq_sub,← mul_sub,fluct_difference K h.hd σ y]
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left (hy i j) h.hd.le) _) (by linarith [h.lower])
  have hg := tanh_contract (mul_nonneg h.hd.le (zero_le_one.trans hb')) hc
    (fluct_small h.hd hs i j) ht ha
  have hd := h.hd
  have hp := mul_le_mul_of_nonneg_left hg (div_pos h.hQ hd).le
  have hr : Q/δ*(δ*b - (δ*b)^3/128) = Q*b-D*b^3/128 := by
    rw [← h.strength]
    field_simp
  rw [hr] at hp
  rw [feedback_eq K β Q hd,feedback_eq K β Q hd]
  unfold Kac.auxTarget
  linarith [(abs_le.mp (h.error hm i)).2,(abs_le.mp (h.error hm j)).1]

theorem Critical.contact (h : Critical K β Q δ m c B D r C)
    (hm : mag σ = m) (hb : threshold D r B*width N ≤ b) (hs : 16*‖fluct K δ σ y‖ ≤ b)
    (hy : ∀ i j, y i-y j ≤ b) (hu : y u-y v = b) :
    velocity K β 1 Q δ σ y u - velocity K β 1 Q δ σ y v ≤ -(D/256)*b^3 := by
  have he := apply_oscillation K
    (h.feedback_diff hm hb hs (contact_cap h.hd hs hu) hy) u v
  rw [velocity_eq,velocity_eq]
  linarith [congrArg (Q*·) hu]

end Kawasaki.Auxiliary
