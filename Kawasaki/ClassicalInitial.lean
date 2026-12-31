import Kawasaki.ClassicalDual
import Kawasaki.DistributionEntropy

/-! Equivalent statement of e:init in the classical weak distribution topology, with entropy preserved. -/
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

namespace TorusDist

theorem classical_entropy (p q : ProbabilityMeasure TorusDist) :
    klDiv (asClassical p).toMeasure (asClassical q).toMeasure = klDiv p.toMeasure q.toMeasure := by
  apply le_antisymm (entropy_map_le classical.continuous.measurable)
  have h := entropy_map_le (P := (asClassical p).toMeasure)
    (Q := (asClassical q).toMeasure) classical.symm.continuous.measurable
  change klDiv (asFourier (asClassical p)).toMeasure (asFourier (asClassical q)).toMeasure ≤ _ at h
  rw [fourier_inverse,fourier_inverse] at h
  exact h

def classicalGrid {N : ℕ} (K : Kac (Grid N)) (d b : ℝ) := classical ∘ grid K d b

theorem classical_initial :
    InitialDistributions π K d b πD ↔
    WeakLimit (Ω := fun n => Config (Grid (size n))) (fun n => (π n).toMeasure)
      (fun n => classicalGrid (K n) d b) (asClassical πD).toMeasure id := by
  constructor
  · intro h
    have hh := ((ProbabilityMeasure.continuous_map classical.continuous).tendsto _).comp h.tendsto
    refine ⟨fun _ => measurable_of_finite _,measurable_id,?_⟩
    rw [show probLaw (asClassical πD).toMeasure (measurable_id (α := ClassicalDual)) =
      asClassical πD from ProbabilityMeasure.toMeasure_injective Measure.map_id]
    rw [show probLaw πD.toMeasure h.limit = πD from
      ProbabilityMeasure.toMeasure_injective Measure.map_id] at hh
    apply Tendsto.congr' _ hh
    exact Eventually.of_forall fun n => ProbabilityMeasure.toMeasure_injective
      (Measure.map_map classical.continuous.measurable (h.meas n))
  intro h
  have hh := ((ProbabilityMeasure.continuous_map classical.symm.continuous).tendsto _).comp h.tendsto
  refine ⟨fun _ => measurable_of_finite _,measurable_id,?_⟩
  rw [show probLaw (asClassical πD).toMeasure h.limit = asClassical πD from
    ProbabilityMeasure.toMeasure_injective Measure.map_id] at hh
  rw [show probLaw πD.toMeasure (measurable_id (α := TorusDist)) = asFourier (asClassical πD)
    by rw [fourier_inverse]; exact ProbabilityMeasure.toMeasure_injective Measure.map_id]
  apply Tendsto.congr' _ hh
  refine Eventually.of_forall fun n => ProbabilityMeasure.toMeasure_injective ?_
  change ((π n).toMeasure.map (classicalGrid (K n) d b)).map classical.symm =
    (π n).toMeasure.map (grid (K n) d b)
  rw [Measure.map_map classical.symm.continuous.measurable (h.meas n)]
  simp [classicalGrid,Function.comp_def]

end TorusDist

end Kawasaki

