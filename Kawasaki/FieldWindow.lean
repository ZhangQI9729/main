import Kawasaki.FieldVersions

/-! Continuous paths in the Skorokhod space. Agreement of coordinates
on overlaps survives closure at continuity points. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [MeasurableSpace W] {ρ : Plane → ℝ} {H : Cutoff ρ} {s T : ℝ}

def continuousWindow {E : Type} [MetricSpace E] (Y : ℝ → W → E)
    (hc : ∀ w, ContinuousOn (fun t => Y t w) (Ici 0)) (T : ℝ) (w : W) : DPath T E :=
  DPath.ofContinuous (windowPath Y hc id continuous_id (fun _ ht => ht.1) w)

theorem measurable_continuousWindow {E : Type} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] (hT : 0 ≤ T)
    {Y : ℝ → W → E} (hm : ∀ t, 0 ≤ t → Measurable (Y t))
    (hc : ∀ w, ContinuousOn (fun t => Y t w) (Ici 0)) :
    Measurable (continuousWindow Y hc T) := by
  letI : MeasurableSpace C(Window T,E) := borel _
  letI : BorelSpace C(Window T,E) := ⟨rfl⟩
  obtain ⟨d,hd⟩ := window_embedding (E := E) hT
  have h : Measurable (windowPath Y hc id continuous_id (T := T) (fun _ ht => ht.1)) :=
    hd.measurable_comp_iff.mp (measurable_pi_lambda _ fun i => hm _ (d i).property.1)
  exact DPath.continuous_ofContinuous.measurable.comp h

namespace FieldVersions

def agreesAt (H : Cutoff ρ) (y : DiagonalPath H) := ∀ i j (t : Window (horizon i))
    (u : Window (horizon j)), (t:ℝ) = u →
    coeff H (-loss i) (y i t) = coeff H (-loss j) (y j u)

theorem closure_agrees {A : Set (DiagonalPath H)} (ha : ∀ x ∈ A, agreesAt H x)
    {y : DiagonalPath H} (hy : y ∈ closure A) (hc : ∀ i, Continuous (y i).val) :
    agreesAt H y := by
  intro i j t u ht
  funext k
  have he (l : ℕ) (r : Window (horizon l)) :
      ContinuousAt (fun z : DiagonalPath H => coeff H (-loss l) (z l r) k) y :=
    (coeff_cont _ _ _).continuousAt.comp
      ((DPath.eval_continuousAt (hc l) r).comp (continuous_apply l).continuousAt)
  exact closure_agree hy (he i t) (he j u) (fun z hz => congrFun (ha z hz i j t u ht) k)

variable (Y : FieldVersions H W)

def path (hs : 0 < s) (T : ℝ) : W → DPath T (Little H (-s)) :=
  continuousWindow (Y.field hs) (Y.continuous hs) T

theorem path_meas (hs : 0 < s) (hT : 0 ≤ T) : Measurable (Y.path hs T) :=
  measurable_continuousWindow hT (fun t _ => Y.measurable hs t) (Y.continuous hs)

theorem path_cut (hs : 0 < s) {i : ℕ} (hi : -s < -loss i) (ht : T ≤ horizon i) (w : W) :
    Y.path hs T w = DPath.cut (lipschitz_weaken H hi) ht (Y.diagonal w i) := by
  apply DPath.ext
  intro t
  exact Y.field_eq hs w hi (DPath.restrictTime ht t)

end FieldVersions
end Kawasaki
