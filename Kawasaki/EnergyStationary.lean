import Kawasaki.EnergyStrong

/-! Canonical invariant law, uniqueness and time-shift ergodicity on H⁻¹ at fixed mean. -/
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

structure StationaryResult (P : Measure W) (Y : FieldVersions H W) (M a d ν A χ : ℝ)
    (Φ : ProbabilityMeasure Spectrum)
    (F : Family H M (wickScale a d ν) ν A χ (1/(a*d^2))) : Prop where
  restart : F.Realizes P Y.history (position Y)
  initial : P.map (position Y 0) = Φ.toMeasure.map state
  support : (Φ.toMeasure.map state).IsOpenPosMeasure
  reversible : ReversibleLaw P (position Y)
  invariant : F.Invariant (Φ.toMeasure.map state)
  strong : ∀ t : ℝ≥0, 0 < t → StrongFeller (F.kernel t)
  unique : ∀ t : ℝ≥0, 0 < t → UniqueFinite (F.kernel t) (Φ.toMeasure.map state)
  ergodicity : ∀ t : ℝ≥0, 0 < t → Ergodic (advance t) (P.map (timeline (position Y)))

theorem stationary_result [IsProbabilityMeasure P] (ha : 0 < a) (hd : 0 < d)
    (hn : 0 < ν) (hc : 0 ≤ χ) (h : StationarySolution P Y M a d ν A χ U V)
    (hi : P.map Y.initial = Φ.toMeasure) (hg : Wick.Canonical M a d ν A χ Φ) :
    ∃ F, StationaryResult P Y M a d ν A χ Φ F := by
  have hinit := position_law hi
  haveI hp := canonical_support hg H ha hd hn
  haveI hμ := Measure.isProbabilityMeasure_map (μ := Φ.toMeasure) state_meas.aemeasurable
  obtain ⟨F,hF⟩ := family_exists hn hc h (by rw [hinit]; exact hp)
  have hm : ∀ t, 0 ≤ t → Measurable[Y.history t] (position Y t) := fun t _ => position_adapted Y t
  have hr := position_rev h
  have hv := F.invariant hF hm hr hinit
  have hs : 0 < 1/(a*d^2) := by positivity
  have hu (t : ℝ≥0) (ht : 0 < t) := unique_finite (hv t) (F.strong hs ht).events
  refine ⟨F,hF,hinit,hp,hr,hv,fun _ => F.strong hs,hu,fun t ht => ?_⟩
  exact ergodic hF hm hr ht (by rw [hinit]; exact hu t ht)

theorem StationaryResult.only {F : Family H M (wickScale a d ν) ν A χ (1/(a*d^2))}
    (h : StationaryResult P Y M a d ν A χ Φ F) [IsProbabilityMeasure μ]
    (hi : F.Invariant μ) : μ = Φ.toMeasure.map state :=
  (h.unique 1 zero_lt_one).prob (hi 1)

end Kawasaki.Energy

