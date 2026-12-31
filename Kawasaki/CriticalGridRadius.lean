import Kawasaki.GridFadeCut
import Kawasaki.FittedDisk
import Kawasaki.CriticalRegularity

/-! The full critical lattice field at arbitrary smooth and sharp radii, before passage to the dynamical limit. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
open Chaos
variable {ρ : Plane → ℝ} {s p : ℝ} {q : ℕ} {r : ℕ → ℝ}

def Kac.radiusError {N : ℕ} (K : Kac (Grid N)) (ρ : Plane → ℝ) (D d b : ℝ)
    (j : ℕ) (sharp : Bool) (R : ℝ) (σ : Config (Grid N)) :=
  K.gridWick d b (K.counterterm d b) j σ - Chaos.gridPowerAt ρ D j sharp R (K.gridX d b σ)


namespace Auxiliary.Ensemble
variable {S : Ensemble} (h : S.Regular)
include h

theorem Regular.full_radius (H : Cutoff ρ) (hD : 0 < S.κ) (hs : 0 < s)
    (hq : q ≤ 3) (hr : unitRadii r) (sharp : Bool) :
    GridFade iter S.joint ρ (-s) (fun i w =>
      (S.K i.2).radiusError ρ S.κ S.d (1/2) q sharp (r i.1) w.1) := by
  cases sharp
  case true =>
    apply (h.full_error H hs (disk_cutoff H hr) hq).congr
    filter_upwards [iter_fst.eventually (eventually_ge_atTop 2)] with i hi
    refine ae_of_all _ fun w => ?_
    rw [Kac.radiusError,error,Kac.wickError,disk_grid ρ hr (show 2 ≤ i.1 from hi)]
    rfl
  have hf := ((h.full_mom H (by norm_num : (0:ℝ)<(1/12)/2) (q:=1) (by decide)).comp
    iter_snd).ext H (s:=1/12) (by norm_num) S.size_iter
  have ha := grid_radius_fade (f := fun (i:ℕ×ℕ) w => (S.K i.2).gridX S.d (1/2) w.1)
    (P := S.joint) H hD hs hq hr S.size_iter iter_fst hf
  apply ((h.full_error H hs (Ψ := fun _ => ρ) (fun _ => H) hq).sub ha).congr
  exact Eventually.of_forall fun i => ae_of_all _ fun w => (sub_sub_sub_cancel_right _ _ _).symm


theorem Regular.radius_marginal (H : Cutoff ρ) (hD : 0 < S.κ) (hs : 0 < s)
    (hq : q ≤ 3) (hr : unitRadii r) (sharp : Bool) (hp : 1 ≤ p) :
    Tendsto (fun i : ℕ × ℕ =>
      (∑ σ, (S.K i.2).gibbs (S.β i.2) (S.m i.2) σ *
        ‖extendField H (-s) ((S.K i.2).radiusError ρ S.κ S.d (1/2) q sharp (r i.1) σ)‖^p)^p⁻¹)
        iter (𝓝 0) := by
  let F (i : ℕ × ℕ) σ :=
    extendField H (-s) ((S.K i.2).radiusError ρ S.κ S.d (1/2) q sharp (r i.1) σ)
  let V (i : ℕ × ℕ) (w : State (S.size i.2)) := F i w.1
  have hc (i) : Continuous (V i) := (continuous_of_discreteTopology (f := F i)).comp continuous_fst
  have hu := (h.full_radius H hD (half_pos hs) hq hr sharp).ext H hs S.size_iter
  have ht := hu.lp (zero_lt_one.trans_le hp)
    ((iter_snd.eventually S.laws).mono fun i hi => hi.allLp (hc i).norm)
  apply ht.congr'
  filter_upwards [iter_snd.eventually S.laws] with i hi
  have hV := (hi.allLp (hc i)).integrable.aestronglyMeasurable
  change lpNorm (fun w => ‖V i w‖) (ENNReal.ofReal p) (S.P i.2) = _
  rw [lpNorm_norm hV,lpNorm_eq_integral_norm_rpow_toReal
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne' ENNReal.ofReal_ne_top hV,
    ENNReal.toReal_ofReal (zero_le_one.trans hp),← hi.marginal (fun σ => ‖F i σ‖^p)]

end Auxiliary.Ensemble

end Kawasaki

