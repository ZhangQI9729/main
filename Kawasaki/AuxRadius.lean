import Kawasaki.GridFadeCut
import Kawasaki.FittedDisk

/-! Approximation in the auxiliary ensemble with unrestricted smooth and sharp radii. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Auxiliary
open Chaos
variable {ι : Type} {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
  {l : Filter ι} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {N : ι → ℕ} {f : ∀ i, Ω i → Grid (N i) → ℝ}
  {s D p : ℝ} {ρ : Plane → ℝ} {q : ℕ} {r : ℕ → ℝ} {j : ι → ℕ}

namespace Ensemble
variable (S : Ensemble)

theorem radius_error (H : Cutoff ρ) (hD : 0 < S.κ) (hs : 0 < s)
    (hq : q ≤ 3) (hr : unitRadii r) (sharp : Bool) :
    GridFade iter S.joint ρ (-s) (fun i w =>
      S.W q i.2 w - gridPowerAt ρ S.κ q sharp (r i.1) (S.Z i.2 w)) := by
  cases sharp
  case true =>
    apply (S.noise_error (disk_cutoff H hr) H hs hq).congr
    filter_upwards [iter_fst.eventually (eventually_ge_atTop 2)] with i hi
    refine ae_of_all _ fun w => ?_
    rw [cutW,disk_grid ρ hr (show 2 ≤ i.1 from hi)]
  have hf := (S.noise_iter H (by norm_num : (0:ℝ)<(1/12)/2)
    (q:=1) (by decide)).ext H (s:=1/12) (by norm_num) (S.hn.comp iter_snd)
  have ha := grid_radius_fade (f := fun (i:ℕ×ℕ) => S.Z i.2) H hD hs hq hr
    (S.hn.comp iter_snd) iter_fst hf
  apply ((S.noise_error (Ψ := fun _ => ρ) (fun _ => H) H hs hq).sub ha).congr
  exact Eventually.of_forall fun i => ae_of_all _ fun w => (sub_sub_sub_cancel_right _ _ _).symm

theorem radius_auxwick (H : Cutoff ρ) (hD : 0 < S.κ) (hs : 0 < s)
    (hq : q ≤ 3) (hr : unitRadii r) (sharp : Bool) (hp : 1 ≤ p) :
    Tendsto (fun i => lpNorm (fun w =>
      gn ρ (-s) (S.W q i.2 w - gridPowerAt ρ S.κ q sharp (r i.1) (S.Z i.2 w)))
      (ENNReal.ofReal p) (S.joint i)) iter (𝓝 0) := by
  apply Fading.lp (S.radius_error H hD hs hq hr sharp) (zero_lt_one.trans_le hp)
  filter_upwards [iter_snd.eventually S.laws] with i h
  exact h.allLp ((gn_cont _ _ _).comp ((S.noise_continuous q _).sub
    ((grid_power_continuous ρ sharp _ _ _ _).comp (noise_cont _ _))))

end Ensemble

end Kawasaki.Auxiliary

