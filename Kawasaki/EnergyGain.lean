import Kawasaki.EnergyDelayLimit

/-! The bounded time-dependent gain and its exact integrating factor. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Energy
open Comparison
variable {T t s r D R L B ε : ℝ} {b c : ℝ → Phase}
    {f u : ℕ → ℝ → Phase} {m n j : ℕ}
variable {δ M A : ℝ} {X : ℝ → Phase}

def gain (T δ t : ℝ) := 1 / (max (T-t) 0 + δ)

theorem gain_pos (hδ : 0 < δ) (T t : ℝ) : 0 < gain T δ t :=
  one_div_pos.mpr (add_pos_of_nonneg_of_pos (le_max_right _ _) hδ)

theorem gain_cont (hδ : 0 < δ) (T : ℝ) : Continuous (gain T δ) :=
  continuous_const.div
    (((continuous_const.sub continuous_id).max continuous_const).add continuous_const)
    (fun _ => (add_pos_of_nonneg_of_pos (le_max_right _ _) hδ).ne')

theorem gain_le (hδ : 0 < δ) (T t : ℝ) : gain T δ t ≤ 1/δ :=
  one_div_le_one_div_of_le hδ (le_add_of_nonneg_left (le_max_right _ _))

theorem gain_eq (ht : t ≤ T) (δ : ℝ) : gain T δ t = 1/(T-t+δ) := by
  rw [gain,max_eq_left (sub_nonneg.mpr ht)]

theorem gain_accum (hδ : 0 < δ) (ht : t ∈ Icc 0 T) :
    accum (gain T δ) t = log (T+δ) - log (T-t+δ) := by
  have hd (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun x => - log (T-x+δ)) (gain T δ s) s := by
    rw [uIcc_of_le ht.1] at hs
    have ha := hs.2.trans ht.2
    have he := ((((hasDerivAt_id' s).const_sub T).add_const δ).log
      (add_pos_of_nonneg_of_pos (sub_nonneg.mpr ha) hδ).ne').neg
    rw [gain_eq ha]
    simpa only [neg_div,neg_neg] using he
  rw [accum,timeLaw,← intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((gain_cont hδ T).intervalIntegrable 0 t),
    sub_zero]
  ring

theorem gain_tilt (hδ : 0 < δ) (ht : t ∈ Icc 0 T) :
    tilt (gain T δ) t = (T+δ)^2 * (gain T δ t)^2 := by
  have hT := ht.1.trans ht.2
  rw [tilt,gain_accum hδ ht,two_mul,exp_add,exp_sub,exp_log (by positivity : 0 < T+δ),
    exp_log (add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) hδ),gain_eq ht.2]
  ring

end Kawasaki.Energy

