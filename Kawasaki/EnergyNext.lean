import Kawasaki.EnergySchedule

/-! Appending an adaptive step preserves past trajectories and all cost bounds. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
variable {l h u : Window T} {Q : Measure (Noise T)} {w v : Noise T}
    {D E : Type} {F : Noise T → D} {G : Noise T → E} {R K : ℝ}
open Comparison
variable {b₁ b₂ : ℝ → Phase} {v₁ v₂ : Noise T}
namespace Schedule
variable (S : Schedule Q σ R l) (d : Decision Q l R)
  (hQ : Wiener T σ Q) (hσ : 0 < σ) (hl : l ≤ h)

def next (hQ : Wiener T σ Q) (hσ : 0 < σ) (hl : l ≤ h) : Schedule Q σ R h where
  U w := S.U w + d.drift h w
  L w := S.L w * d.likelihood σ h w
  control w := S.control w + rectangle l h (d.value w)
  mu := S.mu.add (d.drift_meas _)
  ml := S.ml.mul (d.likelihood_meas _ _)
  pos w := pos_iff_ne_zero.mpr (mul_ne_zero (S.pos w).ne' (bill_pos _ _ _ _ _).ne')
  fin w := ENNReal.mul_lt_top (S.fin w) ENNReal.ofReal_lt_top
  pu := ((S.pu.later hl).pair (d.past_drift hl)).comp (fun z => z.1 + z.2)
  pl := ((S.pl.later hl).pair (d.past_likelihood hl _)).comp (fun z => z.1 * z.2)
  weighted := d.append hQ hσ hl S.mu S.ml S.pu S.pl S.weighted
  cost := S.extend_cost d hQ hσ hl
  bound w s := by
    by_cases hs : s ∈ Ioc l.val h.val
    · rw [Pi.add_apply,S.stop _ _ hs.1,zero_add,rectangle,indicator_of_mem hs]
      exact d.bound _
    rw [Pi.add_apply,rectangle,indicator_of_notMem hs,add_zero]
    exact S.bound _ _
  stop w s hs := by
    have hp : l.val < s := lt_of_le_of_lt hl hs
    rw [Pi.add_apply,S.stop _ _ hp,rectangle,indicator_of_notMem (fun he => hs.not_ge he.2),add_zero]
  lp w := (S.lp w).add (rect_lp _ _ _)
  acts w := (S.acts w).add_rect (S.lp w) hl (d.value w)

theorem old (w : Noise T) (ht : t ≤ l.val) :
    (S.next d hQ hσ hl).control w t = S.control w t := by
  change S.control w t + rectangle l h (d.value w) t = _
  rw [rectangle,indicator_of_notMem (fun he => ht.not_gt he.1),add_zero]

theorem current (w : Noise T) (ht : t ∈ Ioc l.val h.val) :
    (S.next d hQ hσ hl).control w t = d.value w := by
  change S.control w t + rectangle l h (d.value w) t = _
  rw [S.stop _ _ ht.1,zero_add,rectangle,indicator_of_mem ht]

theorem same (w : Noise T) : SameBefore l (S.apply w) ((S.next d hQ hσ hl).apply w) := by
  change SameBefore l (w+S.U w) (w+(S.U w+pulse T l h (d.value w)))
  rw [← add_assoc]
  exact same_pulse _ hl _

end Schedule

end Kawasaki.Energy

