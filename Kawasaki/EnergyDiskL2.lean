import Kawasaki.EnergyDiskMoments

/-! The cubic error tends to zero whenever the projected reference cubes converge in time L². -/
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

theorem diskDefect_limit (ht : 0 ≤ T) (hφ : Tendsto φ atTop atTop)
    (hv : MemLp Q 8 (timeLaw T))
    (h : Tendsto (fun j => ∫ t, ‖diskBlock H D M 3 (φ j) (unfoldPath ht Y t) - Q t‖^2
      ∂timeLaw T) atTop (𝓝 0)) :
    Tendsto (fun j => diskDefect ht D M (φ j) Y Q) atTop (𝓝 0) := by
  have hu := (((approx_limit hv).comp (wide_limit.comp hφ)).add h).const_mul 2
  rw [add_zero,mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => accum_nonneg (fun _ => sq_nonneg _) _)
  filter_upwards [hφ.eventually (eventually_gt_atTop 0)] with j hj
  have ha := two_pow ((approx_lp (wide_pos hj) hv).sub hv)
  have hb := two_pow ((time_cont_lp ((diskBlock_cont H D M 3 (φ j)).comp
    (unfold_cont ht Y)).continuousOn T).sub hv)
  erw [← integral_add ha hb,← integral_const_mul]
  apply integral_mono (diskError_int ht hj D M Y hv) ((ha.add hb).const_mul 2)
  intro t
  simp only [diskError,Pi.sub_apply,Pi.add_apply,Function.comp_apply]
  have he (a b c : Rough H) : ‖a-b‖^2 ≤ 2*(‖a-c‖^2+‖b-c‖^2) := by
    have e := norm_sub_le (a-c) (b-c)
    rw [sub_sub_sub_cancel_right] at e
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) e 2,sq_nonneg (‖a-c‖-‖b-c‖)]
  exact he _ _ _

theorem DiskControl.refine (h : DiskControl ht C D M ν A χ φ Y Q)
    (hψ : Tendsto ψ atTop atTop) : DiskControl ht C D M ν A χ (φ ∘ ψ) Y Q := by
  obtain ⟨⟨K,hK⟩,hl⟩ := h
  exact ⟨⟨K,hψ.eventually hK⟩,hl.comp hψ⟩

end Kawasaki.Energy

