import Mathlib.Analysis.InnerProductSpace.NormPow
import Kawasaki.WeakApproximation

/-! Derivative of the power slope even at the origin and for 2 < p < 3. -/
open Real Filter
open scoped Topology
noncomputable section
namespace Kawasaki
variable {p : ℝ}

def powerSlope (p x : ℝ) := p * |x|^(p-2) * x

theorem powerSlope_cont (hp : 2 ≤ p) : Continuous (powerSlope p) :=
  (continuous_const.mul (continuous_id.abs.rpow_const
    (fun _ => Or.inr (sub_nonneg.mpr hp)))).mul continuous_id

theorem powerSlope_deriv (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (powerSlope p) (p*(p-1)*|x|^(p-2)) x := by
  rcases hp.eq_or_lt with rfl|hp
  · unfold powerSlope
    norm_num
    simpa using (hasDerivAt_id' x).const_mul 2
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have he : powerSlope p =ᶠ[𝓝 x] fun t => -p * (-t)^(p-1) := by
      filter_upwards [gt_mem_nhds hx] with t ht
      rw [powerSlope,abs_of_neg ht,show p-1 = p-2+1 by ring,rpow_add_one (neg_ne_zero.mpr ht.ne)]
      ring
    have hd := (((hasDerivAt_id' x).neg.rpow_const (p := p-1) (Or.inr (by linarith))).const_mul (-p))
    apply HasDerivAt.congr_of_eventuallyEq _ he
    rw [abs_of_neg hx]
    simp only [Pi.neg_apply] at hd
    convert hd using 1
    simp only [show p-1-1 = p-2 by ring]
    ring
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have he : Tendsto (fun t : ℝ => p * |t|^(p-2)) (𝓝[≠] 0) (𝓝 (p*|(0:ℝ)|^(p-2))) :=
      ((continuous_const.mul (continuous_id.abs.rpow_const
        (fun _ => Or.inr (by linarith : 0 ≤ p-2)))).continuousWithinAt)
    rw [abs_zero,zero_rpow (by linarith : p-2 ≠ 0),mul_zero] at he ⊢
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    simp only [powerSlope,zero_add,smul_eq_mul,mul_zero,sub_zero]
    field_simp
  · have he : powerSlope p =ᶠ[𝓝 x] fun t => p*t^(p-1) := by
      filter_upwards [lt_mem_nhds hx] with t ht
      rw [powerSlope,abs_of_pos ht,show p-1 = p-2+1 by ring,rpow_add_one ht.ne',mul_assoc]
    have hd := (((hasDerivAt_id' x).rpow_const (p := p-1) (Or.inr (by linarith))).const_mul p)
    apply HasDerivAt.congr_of_eventuallyEq _ he
    rw [abs_of_pos hx]
    convert hd using 1
    simp only [show p-1-1 = p-2 by ring]
    ring

end Kawasaki

