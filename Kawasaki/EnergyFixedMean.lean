import Kawasaki.EnergyStationary
import Kawasaki.GlobalExistence

/-! Well-posedness, invariant law and ergodicity for every mean in either regime. -/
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

theorem fixed_mean (H : Cutoff ρ) (M A : ℝ) (ha : 0 < a) (hd : 0 < d) (hn : 0 < ν)
    (hr : χ = d^2/(6*a) ∨ (χ = 0 ∧ A < 4*Real.pi^2*ν)) :
    PathwiseField H M a d ν A χ ∧ UniqueFieldLaw H M a d ν A χ ∧
    ∃ (Φ : ProbabilityMeasure Spectrum) (W : Type) (_ : MeasurableSpace W)
      (Q : Measure W) (_ : IsProbabilityMeasure Q) (Y : FieldVersions H W) (U V : WickMap H)
      (F : Family H M (wickScale a d ν) ν A χ (1/(a*d^2))),
      Wick.Canonical M a d ν A χ Φ ∧ Q.map Y.initial = Φ ∧
      StationarySolution Q Y M a d ν A χ U V ∧ StationaryResult Q Y M a d ν A χ Φ F ∧
      ∀ η : ProbabilityMeasure Spectrum, η.toMeasure ≪ Φ.toMeasure →
        ∃ P : Measure W, IsProbabilityMeasure P ∧ InitialChange Q P Y.initial η ∧
          FieldSolution P Y M a d ν A χ U V := by
  obtain ⟨hp,hu,Φ,W,mW,Q,hQ,Y,U,V,hg,hi,hs,hac⟩ := global_existence H M A ha hd hn hr
  have hc : 0 ≤ χ := by
    rcases hr with rfl|⟨rfl,_⟩ <;> positivity
  obtain ⟨F,hF⟩ := stationary_result ha hd hn hc hs hi hg
  exact ⟨hp,hu,Φ,W,mW,Q,hQ,Y,U,V,F,hg,hi,hs,hF,hac⟩

end Kawasaki.Energy

