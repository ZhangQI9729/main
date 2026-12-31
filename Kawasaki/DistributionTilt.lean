import Kawasaki.DistributionEntropy

/-! Density on a finite J₁ path window, written using the initial distribution and its Radon–Nikodym derivative. -/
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
variable {s T : ℝ} {Q : Measure W} {qD : ProbabilityMeasure TorusDist}

def DPath.startDist (H : Cutoff ρ) (s : ℝ) (hT : 0 ≤ T) (y : DPath T (Little H (-s))) :=
  TorusDist.fromLittle H s (y ⟨0,le_rfl,hT⟩)

theorem DPath.startDist_meas (H : Cutoff ρ) (hs : 0 < s) (hT : 0 ≤ T) :
    Measurable (DPath.startDist H s hT) :=
  (TorusDist.little_cont H hs.le).measurable.comp (DPath.eval_measurable _)

theorem FieldVersions.start_dist (Y : FieldVersions H W) (hs : 0 < s) (hT : 0 ≤ T) :
    DPath.startDist H s hT ∘ Y.path hs T = Y.initialDist :=
  funext fun w => congrArg TorusDist.fromModes (Y.consistent hs zero_lt_one w le_rfl)

omit [IsProbabilityMeasure P] in
theorem FieldVersions.tilt_window
    (hi : Q.map Y.initial = (TorusDist.law qD).toMeasure)
    (he : P = Q.withDensity ((TorusDist.law πD).toMeasure.rnDeriv
      (TorusDist.law qD).toMeasure ∘ Y.initial))
    (hs : 0 < s) (hT : 0 ≤ T) :
    P.map (Y.path hs T) = (Q.map (Y.path hs T)).withDensity
      (πD.toMeasure.rnDeriv qD.toMeasure ∘ DPath.startDist H s hT) := by
  have hh := TorusDist.modes_embedding.rnDeriv_map πD.toMeasure qD.toMeasure
  have hi' := initial_distribution hi
  have ha : P = Q.withDensity (πD.toMeasure.rnDeriv qD.toMeasure ∘ Y.initialDist) := by
    rw [he]
    apply withDensity_congr_ae
    have h : ∀ᵐ u ∂Q.map Y.initialDist, (TorusDist.law πD).toMeasure.rnDeriv
        (TorusDist.law qD).toMeasure (TorusDist.modes u) = πD.toMeasure.rnDeriv qD.toMeasure u :=
      hi'.symm ▸ hh
    filter_upwards [ae_of_ae_map Y.initialDist_meas.aemeasurable h] with w hw
    rw [Function.comp_apply,Function.comp_apply,← hw]
    exact congrArg _ (congrFun Y.modes_dist w).symm
  ext B hB
  have hm := Y.path_meas hs hT
  rw [ha,Measure.map_apply hm hB,withDensity_apply _ (hm hB),withDensity_apply _ hB,
    setLIntegral_map hB ((Measure.measurable_rnDeriv _ _).comp (DPath.startDist_meas H hs hT)) hm,
    ← Y.start_dist hs hT]
  rfl

end Kawasaki

