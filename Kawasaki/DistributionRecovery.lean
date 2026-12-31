import Kawasaki.DistributionTilt

/-! c:real in the weak distribution topology, with the density on every finite interval. -/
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

namespace Equilibrium.MainResult

theorem realize_distributions (h : MainResult hx H d M ν A χ Φ)
    (hfin : klDiv πD.toMeasure (TorusDist.recover Φ).toMeasure ≠ ∞) :
    ∃ (π : ∀ n, ProbabilityMeasure (Config (Grid (size n))))
      (η : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (η n))
      (W : Type) (_ : MeasurableSpace W) (P Q : Measure W)
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q) (Y : FieldVersions H W)
      (U V : WickMap H),
      (∀ n, ∀ᵐ σ ∂(π n).toMeasure, mag σ = m n) ∧
      InitialBound hx π ∧ InitialDistributions π K d b πD ∧
      Tendsto (fun n => klDiv (π n).toMeasure (hx n).initialLaw.toMeasure)
        atTop (𝓝 (klDiv πD.toMeasure (TorusDist.recover Φ).toMeasure)) ∧
      (∀ n, InitialChange (μ n) (η n) (X n 0) (π n)) ∧
      StationarySolution Q Y M a d ν A χ U V ∧ FieldSolution P Y M a d ν A χ U V ∧
      P.map Y.initialDist = πD ∧ Q.map Y.initialDist = TorusDist.recover Φ ∧
      ObservedLimit hx η d id P Y ∧ CommonLimit hx d id Q Y ∧
      ∀ s : ℝ, ∀ hs : 0 < s, ∀ T, ∀ hT : 0 ≤ T,
        P.map (Y.path hs T) = (Q.map (Y.path hs T)).withDensity
          (πD.toMeasure.rnDeriv (TorusDist.recover Φ).toMeasure ∘ DPath.startDist H s hT) := by
  have he := TorusDist.law_entropy πD (TorusDist.recover Φ)
  rw [h.equilibrium_law] at he
  rw [← he] at hfin
  obtain ⟨π,η,hη,W,mW,P,Q,hP,hQ,Y,U,V,hsec,hb,hi,hk,hπ,hq,hp,h0,hΦ,hl,hr,ht⟩ :=
    h.recovery hfin
  rw [he] at hk
  have hΦ' : Q.map Y.initial = (TorusDist.law (TorusDist.recover Φ)).toMeasure := by
    rw [h.equilibrium_law,hΦ]
  refine ⟨π,η,hη,W,mW,P,Q,hP,hQ,Y,U,V,hsec,hb,(h.initial_iff hb).mpr hi,hk,hπ,hq,hp,
    FieldVersions.initial_distribution h0,FieldVersions.initial_distribution hΦ',hl,hr,?_⟩
  intro s hs T hT
  apply FieldVersions.tilt_window hΦ' _ hs hT
  rwa [h.equilibrium_law]

end Equilibrium.MainResult

end Kawasaki

