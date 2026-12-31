import Kawasaki.CompletedPast
import Kawasaki.FieldWindow

/-! The entire observed spin history up to s is measurable at s.
For a continuous limiting process, each event of its natural past
is a Borel event of the restricted path. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {s T : ℝ} {W : Type} [m : MeasurableSpace W]

theorem JumpSystem.Chain.past_window {S B E : Type} [Fintype S] [Fintype B]
    {J : JumpSystem S B} {ℓ : J.Schedule} {P : Measure W} {U : ℝ → W → S} (h : Chain ℓ P U)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (hs : 0 ≤ s) (F : S → E) :
    Measurable[h.past s] (h.window s F) := by
  have he (w) := (h.regular w).in_chart s F
  have hm (t : Window s) : Measurable[h.past s] (fun w => h.window s F w t) := by
    letI : MeasurableSpace S := ⊤
    letI : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
    exact (measurable_of_countable F).comp (h.toRawChain.adapted_state t.property.2)
  letI : MeasurableSpace W := h.past s
  exact DPath.measurable_of_charts hs (stepSet_compact s F) he hm

variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ℝ → W → E}

def naturalPast (hm : ∀ t, Measurable (Y t)) : Filtration ℝ m :=
  Filtration.natural Y (fun t => (hm t).stronglyMeasurable)

theorem naturalPast_le (hm : ∀ t, Measurable (Y t)) (hs : 0 ≤ s)
    {V : W → DPath s E} (hv : ∀ w (t : Window s), V w t = Y t w)
    (h0 : ∀ r : ℝ, r ≤ 0 → Y r = Y 0) :
    naturalPast hm s ≤ MeasurableSpace.comap V inferInstance := by
  apply iSup₂_le
  intro r hr
  let i : Window s := ⟨max 0 r,le_max_left _ _,max_le hs hr⟩
  have he : Y r = (fun f : DPath s E => f i) ∘ V := by
    funext w
    change Y r w = V w i
    rw [hv]
    rcases le_total 0 r with h|h
    · simp only [i,max_eq_right h]
    simp only [i,max_eq_left h,h0 r h]
  rw [he]
  exact measurable_iff_comap_le.mp ((DPath.eval_measurable i).comp
    (measurable_iff_comap_le.mpr le_rfl))


end Kawasaki
