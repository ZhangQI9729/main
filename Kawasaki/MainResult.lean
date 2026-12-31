import Kawasaki.GlobalLimits
import Kawasaki.PathwiseField

/-! The conclusions of thm:main, with a separate field for c:real.
The two initial distributions in the entropy comparison live on a
common path realization. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
open JumpSystem
variable {a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {M ν A χ : ℝ} {F : Plane → ℝ} {g R : ℝ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}

namespace Equilibrium

structure MainResult (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (H : Cutoff ρ) (d M ν A χ : ℝ) (Φ : ProbabilityMeasure Spectrum) : Prop where
  pathwise : PathwiseField H M a d ν A χ
  unique : UniqueFieldLaw H M a d ν A χ
  equilibrium :
    ∃ (W : Type) (_ : MeasurableSpace W) (Q : Measure W) (_ : IsProbabilityMeasure Q)
      (Y : FieldVersions H W) (U V : WickMap H),
      StationarySolution Q Y M a d ν A χ U V ∧ Q.map Y.initial = Φ ∧ CommonLimit hx d id Q Y ∧
      ∀ s : ℝ, ∀ hs : 0 < s,
        WeakLimit (Ω := fun n => Config (Grid (size n))) (fun n => (hx n).initialLaw.toMeasure)
          (observedField H (-s) K d b) Q (Y.field hs 0) ∧
        ∀ T, 0 ≤ T → WeakLimit μ (fun n w => sobolevPath H hs ((hx n).fieldPath H d (s/2) T w))
          Q (sobolevPath H hs ∘ Y.path (half_pos hs) T)
  initial : ∀ {π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))} {π₀ : ProbabilityMeasure Spectrum},
    InitialFourier π K d b π₀ → InitialBound hx π →
    ∃ (η : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (η n))
      (W : Type) (_ : MeasurableSpace W) (P Q : Measure W)
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q) (Y : FieldVersions H W)
      (U V : WickMap H),
      (∀ n, InitialChange (μ n) (η n) (X n 0) (π n)) ∧
      StationarySolution Q Y M a d ν A χ U V ∧ FieldSolution P Y M a d ν A χ U V ∧
      P.map Y.initial = π₀ ∧ Q.map Y.initial = Φ ∧ (∀ᵐ x ∂π₀.toMeasure, x ∈ allNegative H) ∧
      klDiv π₀.toMeasure Φ.toMeasure ≠ ∞ ∧
      ObservedLimit hx η d id P Y ∧ CommonLimit hx d id Q Y ∧ P ≪ Q ∧
      ∀ s : ℝ, ∀ hs : 0 < s, ∀ T, 0 ≤ T →
        WeakLimit η (fun n w => sobolevPath H hs ((hx n).fieldPath H d (s/2) T w))
          P (sobolevPath H hs ∘ Y.path (half_pos hs) T) ∧
        klDiv (P.map (Y.path hs T)) (Q.map (Y.path hs T)) ≤
          liminf (fun n => klDiv (π n).toMeasure (hx n).initialLaw.toMeasure) atTop
  recovery : ∀ {π₀ : ProbabilityMeasure Spectrum}, klDiv π₀.toMeasure Φ.toMeasure ≠ ∞ →
    ∃ (π : ∀ n, ProbabilityMeasure (Config (Grid (size n))))
      (η : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (η n))
      (W : Type) (_ : MeasurableSpace W) (P Q : Measure W)
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q) (Y : FieldVersions H W)
      (U V : WickMap H),
      (∀ n, ∀ᵐ σ ∂(π n).toMeasure, mag σ = m n) ∧
      InitialBound hx π ∧ InitialFourier π K d b π₀ ∧
      Tendsto (fun n => klDiv (π n).toMeasure (hx n).initialLaw.toMeasure)
        atTop (𝓝 (klDiv π₀.toMeasure Φ.toMeasure)) ∧
      (∀ n, InitialChange (μ n) (η n) (X n 0) (π n)) ∧
      StationarySolution Q Y M a d ν A χ U V ∧ FieldSolution P Y M a d ν A χ U V ∧
      P.map Y.initial = π₀ ∧ Q.map Y.initial = Φ ∧
      ObservedLimit hx η d id P Y ∧ CommonLimit hx d id Q Y ∧
      P = Q.withDensity (π₀.toMeasure.rnDeriv Φ.toMeasure ∘ Y.initial)

theorem main_of_estimates {Φ : ProbabilityMeasure Spectrum}
    (h : FieldEstimates hx H d M ν A χ)
    (hp : PathwiseField H M a d ν A χ) (hu : UniqueFieldLaw H M a d ν A χ)
    (hg : StationaryMarginal H M a d ν A χ Φ) : MainResult hx H d M ν A χ Φ where
  pathwise := hp
  unique := hu
  equilibrium := equilibrium_paths h hu hg
  initial hi hb := initial_paths h hi hu hg hb
  recovery hfin := realize_paths h hu hg hfin

end Equilibrium
end Kawasaki
