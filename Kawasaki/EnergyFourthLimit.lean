import Kawasaki.EnergyProjectionLimit

/-! Control of the fourth power of the difference of two projections. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}

def fourthGap (ρ : Plane → ℝ) (m n : ℕ) (p : Phase) :=
  ‖profile ρ m p - profile ρ n p‖^4

theorem fourthGap_cont (ρ : Plane → ℝ) (m n : ℕ) : Continuous (fourthGap ρ m n) :=
  ((profile_cont ρ m).sub (profile_cont ρ n)).norm.pow 4

theorem fourthGap_nn (ρ : Plane → ℝ) (m n : ℕ) (p : Phase) : 0 ≤ fourthGap ρ m n p :=
  pow_nonneg (norm_nonneg _) _

theorem H1.fourthGap_le (h : H1 p) (H : Cutoff ρ) (hm : 0 < m) (hn : 0 < n) :
    fourthGap ρ m n p ≤ (16*H.smoothC^4)*‖function4 ρ p‖^4 := by
  have he (J) (hJ : 0 < J) : ‖profile ρ J p‖ ≤ H.smoothC * ‖function4 ρ p‖ := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
      (mul_nonneg H.smoothC_pos.le (norm_nonneg _))
    rw [profile_norm H hJ,mul_pow]
    exact h.fourth_le H hJ
  have hu := (norm_sub_le _ _).trans (add_le_add (he _ hm) (he _ hn))
  exact (pow_le_pow_left₀ (norm_nonneg _) hu 4).trans_eq (by ring)

theorem Spends.fourthGap_zero (h : Spends ht ρ ν χ X B) (H : Cutoff ρ)
    (hn : 0 < ν) (hc : 0 < χ) {a b : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    Tendsto (fun j => ∫ s, fourthGap ρ (a j) (b j) (unfoldPath ht X s) ∂timeLaw T)
      atTop (𝓝 0) := by
  have hs := (h.h1 H hn hc.le).1
  have hi := (h.l4 H hn hc).1
  have hg : Integrable (fun t => ‖function4 ρ (unfoldPath ht X t)‖^4) (timeLaw T) :=
    (show MemLp _ (↑(4:ℕ)) _ from by simpa using hi).integrable_norm_pow (by decide)
  rw [← integral_zero (μ := timeLaw T) (G := ℝ)]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ (hg.const_mul (16*H.smoothC^4))
  · filter_upwards [hs] with s h'
    have hl := h'.converges H
    simpa only [Pi.zero_apply,sub_self,norm_zero,zero_pow (by decide : 4 ≠ 0)]
      using (((hl.comp ha).sub (hl.comp hb)).norm.pow 4)
  · exact Eventually.of_forall fun j =>
      ((fourthGap_cont ρ (a j) (b j)).comp (unfold_cont ht X)).aestronglyMeasurable
  filter_upwards [ha.eventually (eventually_gt_atTop 0),hb.eventually
    (eventually_gt_atTop 0)] with j hj hj'
  filter_upwards [hs] with s h'
  rw [Real.norm_of_nonneg (fourthGap_nn _ _ _ _)]
  exact h'.fourthGap_le H hj hj'

end Kawasaki.Energy

