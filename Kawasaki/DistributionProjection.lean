import Kawasaki.DistributionInitial

/-! Projection of a path limit at time zero in the distribution topology. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
open JumpSystem
variable {a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ η : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (η n)]
    {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {M ν A χ : ℝ} {Φ π₀ : ProbabilityMeasure Spectrum}
    {π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))}
    {πD : ProbabilityMeasure TorusDist}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
    {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : FieldVersions H W}

def TorusDist.recover (p : ProbabilityMeasure Spectrum) :=
  p.map TorusDist.from_meas.aemeasurable

theorem TorusDist.recover_law (p : ProbabilityMeasure TorusDist) : recover (law p) = p := by
  apply ProbabilityMeasure.toMeasure_injective
  change (p.toMeasure.map modes).map fromModes = _
  rw [Measure.map_map from_meas modes_cont.measurable,show fromModes ∘ modes = id from
    funext from_modes,Measure.map_id]

def FieldVersions.initialDist (Y : FieldVersions H W) := TorusDist.fromModes ∘ Y.initial

theorem FieldVersions.initialDist_meas (Y : FieldVersions H W) : Measurable Y.initialDist :=
  TorusDist.from_meas.comp Y.initial_meas

theorem FieldVersions.modes_dist (Y : FieldVersions H W) :
    TorusDist.modes ∘ Y.initialDist = Y.initial :=
  funext fun w => TorusDist.modes_little H zero_le_one (Y.field zero_lt_one 0 w)

omit [IsProbabilityMeasure P] in
theorem FieldVersions.initial_distribution (hi : P.map Y.initial = (TorusDist.law πD).toMeasure) :
    P.map Y.initialDist = πD.toMeasure := by
  apply TorusDist.modes_embedding.map_injective
  rw [Measure.map_map TorusDist.modes_cont.measurable Y.initialDist_meas,Y.modes_dist,hi]
  rfl

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem Equilibrium.ObservedLimit.dist_initial (hl : ObservedLimit hx η d id P Y)
    (hπ : ∀ n, InitialChange (μ n) (η n) (X n 0) (π n))
    (hi : P.map Y.initial = π₀.toMeasure) :
    InitialDistributions π K d b (TorusDist.recover π₀) := by
  let t : Window 0 := ⟨0,le_rfl,le_rfl⟩
  have hp := hl 1 zero_lt_one 0 le_rfl
  have he : WeakLimit (Ω := fun n => Config (Grid (size n))) (fun n => (π n).toMeasure)
      (fun n => TorusDist.grid (K n) d b) P Y.initialDist := by
    refine WeakLimit.push (μ := η) (Z := fun n => X n 0) ?_ (fun _ => measurable_of_countable _)
      (fun n => (hπ n).meas) (fun n => (hπ n).init)
    refine hp.mapping (fun y => TorusDist.fromLittle H 1 (y t))
      (fun n => (measurable_of_countable (TorusDist.grid (K n) d b)).comp (hπ n).meas)
      Y.initialDist_meas
      (Eventually.of_forall fun n => ae_of_all _ fun w => ?_) (ae_of_all _ fun _ => rfl) ?_
    · exact congrArg TorusDist.fromModes
        (extendField_fourier H (-1) ((K n).gridX d b (X n 0 w))).symm
    exact ae_of_all _ fun w => (TorusDist.little_cont H zero_le_one).continuousAt.comp
      (DPath.eval_continuousAt (f := Y.path zero_lt_one 0 w)
        (windowPath _ (Y.continuous zero_lt_one) id continuous_id (T := 0)
          (fun _ hu => hu.1) w).continuous t)
  refine ⟨he.meas,measurable_id,?_⟩
  have he' : probLaw P he.limit =
      probLaw (TorusDist.recover π₀).toMeasure (measurable_id (α := TorusDist)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (TorusDist.fromModes ∘ Y.initial) =
      (π₀.toMeasure.map TorusDist.fromModes).map id
    rw [Measure.map_id,← Measure.map_map TorusDist.from_meas Y.initial_meas,hi]
  exact he' ▸ he.tendsto

end Kawasaki

