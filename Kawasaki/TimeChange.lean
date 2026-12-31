import Kawasaki.PathContinuous
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp

/-! Align finitely many interior knots. A sum of small tent functions
perturbs the identity by a Lipschitz map of constant strictly below one. -/
open Filter Set Finset
open scoped Topology
noncomputable section
namespace Kawasaki
variable {T d : ℝ} {ι : Type} [Fintype ι]

def tent (d u t : ℝ) := max (1-|t-u|/d) 0

theorem tent_zero {t u : ℝ} (hd : 0 < d) (h : d ≤ |t-u|) : tent d u t = 0 :=
  max_eq_right (sub_nonpos.mpr ((one_le_div hd).mpr h))

theorem tent_bound (hd : 0 < d) (u t : ℝ) : |tent d u t| ≤ 1 := by
  unfold tent
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (by positivity)) zero_le_one

theorem tent_lip (hd : 0 < d) (u s t : ℝ) :
    |tent d u s - tent d u t| ≤ |s-t|/d := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  exact (abs_abs_sub_abs_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right,abs_sub_comm])

def moveCost (u v : ι → ℝ) := ∑ i, |v i-u i|
def shiftTime (d : ℝ) (u v : ι → ℝ) (t : ℝ) := ∑ i, (v i-u i)*tent d (u i) t

variable {u v : ι → ℝ}

theorem moveCost_cont (u : ι → ℝ) : Continuous (moveCost u) :=
  continuous_finset_sum _ fun i _ => ((continuous_apply i).sub continuous_const).abs

@[simp] theorem moveCost_self (u : ι → ℝ) : moveCost u u = 0 := by simp [moveCost]

theorem shift_bound (hd : 0 < d) (u v : ι → ℝ) (t : ℝ) :
    |shiftTime d u v t| ≤ moveCost u v := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (tent_bound hd _ _)

theorem shifted_mono (hd : 0 < d) (hc : moveCost u v < d) :
    StrictMono (fun t => t + shiftTime d u v t) := by
  intro s t hst
  have he : |shiftTime d u v s - shiftTime d u v t| ≤ moveCost u v * (|s-t|/d) := by
    rw [shiftTime,shiftTime,← sum_sub_distrib,moveCost,sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (tent_lip hd _ _ _) (abs_nonneg _)
  have hu : |s-t| = t-s := by rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hst)]
  rw [hu] at he
  have hh := mul_lt_mul_of_pos_right hc (div_pos (sub_pos.mpr hst) hd)
  rw [mul_div_cancel₀ _ hd.ne'] at hh
  dsimp only
  linarith [(abs_le.mp he).2]

theorem interval_iso {φ : ℝ → ℝ} (hm : StrictMono φ) (hc : Continuous φ)
    (hz : φ 0 = 0) (ht : φ T = T) :
    ∃ e : Window T ≃o Window T, ∀ t, (e t : ℝ) = φ t := by
  have he (t : Window T) : φ t ∈ Window T :=
    ⟨hz.symm.le.trans (hm.monotone t.property.1),(hm.monotone t.property.2).trans_eq ht⟩
  let e (t : Window T) : Window T := ⟨φ t,he t⟩
  have hu : StrictMono e := fun _ _ h => hm h
  have hs : Function.Surjective e := by
    intro t
    have hh := t.property.1.trans t.property.2
    have hv : (t:ℝ) ∈ Set.Icc (φ 0) (φ T) := by rw [hz,ht]; exact t.property
    obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc hh hc.continuousOn hv
    exact ⟨⟨x,hx⟩,Subtype.ext hxe⟩
  exact ⟨hu.orderIsoOfSurjective e hs,fun _ => rfl⟩

end Kawasaki
