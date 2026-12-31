import Kawasaki.DistributionField

/-! e:init on the weak distribution space implies convergence of each finite group of modes. -/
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

def InitialDistributions (π : ∀ n, ProbabilityMeasure (Config (Grid (size n))))
    (K : ∀ n, Kac (Grid (size n))) (d b : ℝ) (πD : ProbabilityMeasure TorusDist) :=
  WeakLimit (Ω := fun n => Config (Grid (size n))) (fun n => (π n).toMeasure)
    (fun n => TorusDist.grid (K n) d b) πD.toMeasure id

def TorusDist.law (p : ProbabilityMeasure TorusDist) :=
  p.map TorusDist.modes_cont.measurable.aemeasurable

theorem InitialDistributions.fourier (hi : InitialDistributions π K d b πD) :
    InitialFourier π K d b (TorusDist.law πD) := by
  intro S
  let f := S.restrict ∘ TorusDist.modes
  have hf : Continuous f := continuous_pi fun k =>
    (continuous_apply (k : Frequency)).comp TorusDist.modes_cont
  have hu := ((ProbabilityMeasure.continuous_map hf).tendsto _).comp hi.tendsto
  refine ⟨fun n => measurable_of_finite _,Finset.measurable_restrict _,?_⟩
  have he : (probLaw πD.toMeasure hi.limit).map hf.measurable.aemeasurable =
      probLaw (TorusDist.law πD).toMeasure (Finset.measurable_restrict S) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (πD.toMeasure.map id).map f = (πD.toMeasure.map TorusDist.modes).map (S.restrict : Spectrum → _)
    rw [Measure.map_id,Measure.map_map (Finset.measurable_restrict _) TorusDist.modes_cont.measurable]
  rw [he] at hu
  apply hu.congr'
  refine Eventually.of_forall fun n => ProbabilityMeasure.toMeasure_injective ?_
  change ((π n).toMeasure.map (TorusDist.grid (K n) d b)).map f =
    (π n).toMeasure.map (fun σ => S.restrict (gridSpectrum (K n) d b σ))
  rw [Measure.map_map hf.measurable (hi.meas n)]
  simp only [f,Function.comp_def,TorusDist.modes_grid]

end Kawasaki

