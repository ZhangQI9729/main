import Kawasaki.EnergyDiskTail

/-! A strong convergence criterion at any reference initial point. -/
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
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}
variable {k : Frequency} {V : ℝ}

theorem DiskControl.convergence (he : DiskControl ht C D M ν A χ ψ Y Q)
    (h : Tracks ht M D ν A χ φ p w Y P Q) (hd : Dual ρ C)
    (hν : 0 < ν) (hc : 0 < χ) (hψ : Tendsto ψ atTop atTop)
    {F : ℕ → Trajectory T} (hx : ∀ᶠ j in atTop, Galerkin ht ρ D M ν A χ (ψ j) p w (F j)) :
    Tendsto F atTop (𝓝 Y) := by
  obtain ⟨⟨K,hK⟩,hl⟩ := he
  have hu := ((hl.const_mul (2*residualCost C ν χ)).const_mul (exp K)).sqrt
  rw [mul_zero,mul_zero,sqrt_zero] at hu
  have hh : Tendsto (fun j => F j - diskPath (ψ j) Y) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hx,hK,hψ.eventually (eventually_gt_atTop 0)] with j hj hk hn
    refine (ContinuousMap.norm_le _ (sqrt_nonneg _)).mpr fun s =>
      le_sqrt_of_sq_le ((hj.disk_bound h hd hn hν hc s).trans ?_)
    have hb : 0 ≤ diskDefect ht D M (ψ j) Y Q := accum_nonneg (fun _ => sq_nonneg _) _
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr hk)
      (mul_nonneg (mul_nonneg (by norm_num) (residualCost_nn C χ hν)) hb)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    hh.add ((diskPath_limit Y).comp hψ)

end Kawasaki.Energy

