import Kawasaki.EnergySpendsSub

/-! Strong gradient convergence and uniform control by the L⁴ representative. -/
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

theorem H1.grad_le (h : H1 p) (H : Cutoff ρ) (J : ℕ) :
    gradAt ρ J p ≤ gradFull p := by
  apply le_trans _ (Summable.sum_le_tsum (cut (2*J)) (fun _ _ => modeCost_nn p _) h)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [row,spectrum_read]
  exact mul_le_mul_of_nonneg_left (filtered_le H J i (amplitudes p i)) (rate_pos i).le

theorem H1.grad_limit (h : H1 p) (H : Cutoff ρ) :
    Tendsto (fun J => gradAt ρ J p) atTop (𝓝 (gradFull p)) := by
  have hl : Tendsto (fun J => ∑ i ∈ cut J, modeCost p i) atTop (𝓝 (gradFull p)) :=
    (Summable.hasSum h).comp cut_cofinal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    ((eventually_gt_atTop 0).mono (fun _ hJ => low_cost H hJ (Finset.Subset.refl _) _))
    (Eventually.of_forall fun J => h.grad_le H J)

theorem H1.fourth_le (h : H1 p) (H : Cutoff ρ) (hJ : 0 < J) :
    fourthAt ρ J p ≤ H.smoothC^4*‖function4 ρ p‖^4 := by
  apply ge_of_tendsto (((h.converges H).norm.pow 4).const_mul _)
  filter_upwards [eventually_ge_atTop (2*J)] with n hn
  rw [profile_norm H (by omega : 0 < n)]
  exact fourth_nested H hJ hn _

theorem Spends.grad_limit (h : Spends ht ρ ν χ X B) (H : Cutoff ρ)
    (hn : 0 < ν) (hc : 0 ≤ χ) :
    Tendsto (fun J => ∫ s, gradAt ρ J (unfoldPath ht X s) ∂timeLaw T) atTop
      (𝓝 (∫ s, gradFull (unfoldPath ht X s) ∂timeLaw T)) := by
  obtain ⟨ha,hi,_⟩ := h.h1 H hn hc
  refine tendsto_integral_of_dominated_convergence _ (fun J =>
    ((gradAt_cont ρ J).comp (unfold_cont ht X)).aestronglyMeasurable)
    hi ?_ (ha.mono fun _ hh => hh.grad_limit H)
  intro J
  filter_upwards [ha] with s hs
  rw [Real.norm_of_nonneg (show 0 ≤ gradAt ρ J (unfoldPath ht X s) from grad_nn _ _)]
  exact hs.grad_le H _

end Kawasaki.Energy

