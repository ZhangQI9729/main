import Kawasaki.RadiusGridStep
import Kawasaki.NoiseLp
import Kawasaki.RadiusWindow

/-! Vanishing radius error from negative-norm moments alone. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Auxiliary
open Chaos
variable {ι : Type} {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
  {l : Filter ι} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {N : ι → ℕ} {f : ∀ i, Ω i → Grid (N i) → ℝ}
  {s D p : ℝ} {ρ : Plane → ℝ} {q : ℕ} {r : ℕ → ℝ} {j : ι → ℕ}

theorem grid_radius_fade (H : Cutoff ρ) (hD : 0 < D) (hs : 0 < s)
    (hq : q ≤ 3) (hr : unitRadii r) (hn : Tendsto N l atTop) (hj : Tendsto j l atTop)
    (hu : Moments l P (fun i w => ‖extendField H (-(1/12)) (f i w)‖)) :
    GridFade l P ρ (-s) (fun i w => gridPowerAt ρ D q false (r (j i)) (f i w) -
      gridCutWick ρ q (j i) (smoothVariance ρ D (j i)) (f i w)) := by
  obtain ⟨L,_,hb⟩ := H.grid_radius_step hD
  obtain ⟨C,hC,he⟩ := grid_sup H hs.le
  have ht : Tendsto (fun i => (j i:ℝ)^(-(1/4):ℝ)) l (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp (tendsto_natCast_atTop_atTop.comp hj)
  apply ((Fading.scalar ht).mul ((Moments.const (C*L)).mul (((Moments.const 1).add hu).pow 3))).mono
  filter_upwards [hn.eventually (eventually_ge_atTop 16),hj.eventually (eventually_ge_atTop 1)] with i hi hi'
  refine ae_of_all _ fun w => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  refine (he _ hi _).trans ((mul_le_mul_of_nonneg_left (hb _ _ hi' (hr _).1 (hr _).2 _ hq _) hC.le).trans ?_)
  exact le_trans (le_of_eq (by ring)) (le_abs_self _)

theorem grid_power_continuous (ρ : Plane → ℝ) (sharp : Bool) (D R : ℝ) (n q : ℕ) :
    Continuous (fun f : Grid n → ℝ => gridPowerAt ρ D q sharp R f) := by
  refine continuous_pi fun x => (hermite_continuous (varianceAt ρ D sharp R) q).comp
    (show Continuous (fun f : Grid n → ℝ => gridAt ρ sharp R f x) from ?_)
  simp only [gridAt,gridOp_conv,convGrid]
  fun_prop

end Kawasaki.Auxiliary

