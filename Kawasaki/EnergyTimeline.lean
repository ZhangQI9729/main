import Kawasaki.EnergyInvariant
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent

/-! The stationary path law on all nonnegative times. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {σ : ℝ} {Q : Measure (Noise T)} {B : RealMode → ℝ → W → ℝ}
  {x y z : Phase} {w u : Noise T} {L : ℝ}
open scoped BoundedContinuousFunction
variable {X : ℝ → W → Phase} {E : Evolution H M D ν A χ σ T}
  {μ : Measure Phase} {Φ : ProbabilityMeasure Spectrum}

abbrev Timeline := ℝ≥0 → Phase

def timeline (X : ℝ → W → Phase) (w : W) (t : ℝ≥0) := X t w
def advance (r : ℝ≥0) (x : Timeline) (t : ℝ≥0) := x (r+t)

theorem timeline_meas (hr : ReversibleLaw P X) : Measurable (timeline X) :=
  measurable_pi_lambda _ fun t => hr.meas _ t.property

theorem advance_meas (r : ℝ≥0) : Measurable (advance r) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem advance_preserving [IsFiniteMeasure P] (hr : ReversibleLaw P X) (r : ℝ≥0) :
    MeasurePreserving (advance r) (P.map (timeline X)) (P.map (timeline X)) := by
  refine ⟨advance_meas r,?_⟩
  rw [Measure.map_map (advance_meas r) (timeline_meas hr)]
  apply pi_law_ext
  intro J
  rw [Measure.map_map (Finset.measurable_restrict _) ((advance_meas r).comp (timeline_meas hr)),
    Measure.map_map (Finset.measurable_restrict _) (timeline_meas hr)]
  exact (hr.shift r r.property J (fun t => t.val.val) (fun t => t.val.property)
    (fun t => add_nonneg r.property t.val.property)).symm

theorem advance_iterate (r : ℝ≥0) (n : ℕ) : (advance r)^[n] = advance (n*r) := by
  induction n with
  | zero => ext x t; simp [advance]
  | succ n ih =>
    rw [Function.iterate_succ,ih]
    funext x t
    simp [advance,add_mul,add_comm,add_left_comm]

theorem advance_invariant {S : Set Timeline} {δ : ℝ≥0} (h : advance δ ⁻¹' S = S)
    (n : ℕ) : advance (n*δ) ⁻¹' S = S := by
  rw [← advance_iterate]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ,preimage_comp,ih,h]

theorem future_past (hm : ∀ t, 0 ≤ t → Measurable[𝓕 t] (X t)) {S : Set Timeline}
    (hS : S ∈ measurableCylinders (fun _ : ℝ≥0 => Phase)) :
    ∃ r : ℝ≥0, ∀ u : ℝ≥0, r ≤ u → MeasurableSet[𝓕 u] (timeline X ⁻¹' S) := by
  obtain ⟨J,B,hB,rfl⟩ := (mem_measurableCylinders _).mp hS
  obtain ⟨r,hr⟩ := J.exists_le
  refine ⟨r,fun u hu => ?_⟩
  letI : MeasurableSpace W := 𝓕 u
  have he : Measurable[𝓕 u] (fun w (t : J) => X t.val w) :=
    measurable_pi_lambda _ fun t => (hm _ t.val.property).mono
      (𝓕.mono (show t.val.val ≤ u from (hr _ t.property).trans hu)) le_rfl
  exact he hB

end Kawasaki.Energy

