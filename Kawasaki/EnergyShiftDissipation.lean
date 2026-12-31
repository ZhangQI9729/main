import Kawasaki.EnergyShiftCoercion

/-! Passage to the continuum in both positive terms of the energy estimate. -/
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

def gradTime (ht : 0 ≤ T) (X : Trajectory T) (t : ℝ) :=
  accum (fun s => gradFull (unfoldPath ht X s)) t

def fourthTime (ht : 0 ≤ T) (ρ : Plane → ℝ) (X : Trajectory T) (t : ℝ) :=
  accum (fun s => ‖function4 ρ (unfoldPath ht X s)‖^4) t

theorem gradTime_nn (ht : 0 ≤ T) (X : Trajectory T) (t : ℝ) : 0 ≤ gradTime ht X t :=
  integral_nonneg fun _ => tsum_nonneg (modeCost_nn _)

theorem fourthTime_nn (ht : 0 ≤ T) (ρ : Plane → ℝ) (X : Trajectory T) (t : ℝ) :
    0 ≤ fourthTime ht ρ X t := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _

theorem FiniteEnergy.fourth_int (hx : FiniteEnergy ht ρ χ X) (hc : 0 < χ) :
    Integrable (fun t => ‖function4 ρ (unfoldPath ht X t)‖^4) (timeLaw T) :=
  (show MemLp _ (↑(4:ℕ)) _ from by simpa using hx.2.2 hc).integrable_norm_pow (by decide)

theorem FiniteEnergy.fourth_limit (hx : FiniteEnergy ht ρ χ X) (H : Cutoff ρ)
    (hc : 0 < χ) :
    Tendsto (fun m => ∫ t, fourthAt ρ m (unfoldPath ht X t) ∂timeLaw T) atTop
      (𝓝 (fourthTime ht ρ X T)) := by
  apply tendsto_integral_filter_of_dominated_convergence _ _ _
    ((hx.fourth_int hc).const_mul (H.smoothC^4))
  · filter_upwards [hx.1] with t hh
    refine ((hh.converges H).norm.pow 4).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact profile_norm H hm _
  · exact Eventually.of_forall fun m =>
      ((fourthAt_cont ρ m).comp (unfold_cont ht X)).aestronglyMeasurable
  filter_upwards [eventually_gt_atTop 0] with m hm
  filter_upwards [hx.1] with t hh
  rw [Real.norm_of_nonneg (show 0 ≤ fourthAt ρ m (unfoldPath ht X t) from sq_nonneg _)]
  exact hh.fourth_le H hm

theorem FiniteEnergy.dis_limit (hx : FiniteEnergy ht ρ χ X) (H : Cutoff ρ)
    (hn : 0 < ν) (hc : 0 < χ) (hφ : Tendsto φ atTop atTop) (hψ : Tendsto ψ atTop atTop) :
    Tendsto (fun j => accum (dissipation ht ρ ν χ (φ j) (ψ j) X) T) atTop
      (𝓝 (ν/4*gradTime ht X T + χ/4*fourthTime ht ρ X T)) := by
  obtain ⟨_,he⟩ := hx.spends H hn hc.le
  have hg := ((he.grad_limit H hn hc.le).comp hφ).const_mul (ν/4)
  have hh := ((hx.fourth_limit H hc).comp hψ).const_mul (χ/4)
  refine (hg.add hh).congr fun j => ?_
  unfold accum dissipation
  erw [integral_add ((time_int ((gradAt_cont ρ (φ j)).comp (unfold_cont ht X)) T).const_mul _)
    ((time_int ((fourthAt_cont ρ (ψ j)).comp (unfold_cont ht X)) T).const_mul _)]
  rw [integral_const_mul,integral_const_mul]; rfl

end Kawasaki.Energy

