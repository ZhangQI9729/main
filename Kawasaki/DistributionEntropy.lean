import Kawasaki.DistributionProjection

/-! Entropy and initial data can be transported in either direction between the two measurable models. -/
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

theorem law_entropy (p q : ProbabilityMeasure TorusDist) :
    klDiv (law p).toMeasure (law q).toMeasure = klDiv p.toMeasure q.toMeasure := by
  apply le_antisymm (entropy_map_le modes_cont.measurable)
  have h := entropy_map_le (P := (law p).toMeasure) (Q := (law q).toMeasure) from_meas
  change klDiv (recover (law p)).toMeasure (recover (law q)).toMeasure ≤ _ at h
  rw [recover_law,recover_law] at h
  exact h

omit [IsProbabilityMeasure P] in
theorem law_recover_of_initial (h : P.map Y.initial = π₀.toMeasure) :
    law (recover π₀) = π₀ := by
  apply ProbabilityMeasure.toMeasure_injective
  change (π₀.toMeasure.map fromModes).map modes = _
  rw [← h,Measure.map_map from_meas Y.initial_meas]
  change (P.map Y.initialDist).map modes = _
  rw [Measure.map_map modes_cont.measurable Y.initialDist_meas,Y.modes_dist]

end TorusDist

namespace Equilibrium.MainResult

theorem initial_iff (Hmain : MainResult hx H d M ν A χ Φ) (hb : InitialBound hx π) :
    InitialDistributions π K d b πD ↔ InitialFourier π K d b (TorusDist.law πD) := by
  refine ⟨InitialDistributions.fourier,fun hi => ?_⟩
  obtain ⟨η,hη,W,mW,P,Q,hP,hQ,Y,U,V,hπ,_,_,h0,_,_,_,hl,_⟩ := Hmain.initial hi hb
  simpa only [TorusDist.recover_law] using hl.dist_initial hπ h0

theorem equilibrium_law (Hmain : MainResult hx H d M ν A χ Φ) :
    TorusDist.law (TorusDist.recover Φ) = Φ := by
  obtain ⟨_,_,_,_,_,_,_,_,he,_⟩ := Hmain.equilibrium
  exact TorusDist.law_recover_of_initial he

end Equilibrium.MainResult

end Kawasaki

