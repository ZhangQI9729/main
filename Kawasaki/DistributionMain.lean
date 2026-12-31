import Kawasaki.DistributionRecovery
import Kawasaki.Definition

/-! thm:main (i) and (iii) with initial data in the weak topology and the martingale formulation of def:martingale. -/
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

theorem Equilibrium.MainResult.distribution_paths
    (h : Equilibrium.MainResult hx H d M ν A χ Φ)
    (hi : InitialDistributions π K d b πD) (hb : Equilibrium.InitialBound hx π) :
    ∃ (η : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (η n))
      (W : Type) (_ : MeasurableSpace W) (P Q : Measure W)
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q) (Y : FieldVersions H W)
      (U V : WickMap H),
      (∀ n, InitialChange (μ n) (η n) (X n 0) (π n)) ∧
      StationarySolution Q Y M a d ν A χ U V ∧
      MartingaleSolution P Y.history Y M a d ν A χ (U ∘ Y.base) (V ∘ Y.base) ∧
      P.map Y.initialDist = πD ∧ Q.map Y.initialDist = TorusDist.recover Φ ∧
      (∀ᵐ x ∂πD.toMeasure, x.modes ∈ allNegative H) ∧
      klDiv πD.toMeasure (TorusDist.recover Φ).toMeasure ≠ ∞ ∧
      Equilibrium.ObservedLimit hx η d id P Y ∧ Equilibrium.CommonLimit hx d id Q Y ∧ P ≪ Q ∧
      ∀ s : ℝ, ∀ hs : 0 < s, ∀ T, 0 ≤ T →
        WeakLimit η (fun n w => sobolevPath H hs ((hx n).fieldPath H d (s/2) T w))
          P (sobolevPath H hs ∘ Y.path (half_pos hs) T) ∧
        klDiv (P.map (Y.path hs T)) (Q.map (Y.path hs T)) ≤
          liminf (fun n => klDiv (π n).toMeasure (hx n).initialLaw.toMeasure) atTop := by
  obtain ⟨η,hη,W,mW,P,Q,hP,hQ,Y,U,V,hπ,hq,hp,h0,hΦ,hu,hf,hl,hr,hac,he⟩ :=
    h.initial hi.fourier hb
  have hΦ' : Q.map Y.initial = (TorusDist.law (TorusDist.recover Φ)).toMeasure := by
    rw [h.equilibrium_law,hΦ]
  refine ⟨η,hη,W,mW,P,Q,hP,hQ,Y,U,V,hπ,hq,hp.martingaleSolution,
    FieldVersions.initial_distribution h0,FieldVersions.initial_distribution hΦ',
    ae_of_ae_map TorusDist.modes_cont.measurable.aemeasurable hu,?_,hl,hr,hac,he⟩
  rw [← TorusDist.law_entropy,h.equilibrium_law]
  exact hf

end Kawasaki

