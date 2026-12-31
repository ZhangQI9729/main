import Kawasaki.Manuscript
import Kawasaki.NormalizedProfile

/-! Critical case of thm:main with the exact normalizations in the manuscript.
The moment estimates and cutoff approximation are explicit conclusions. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem
variable {a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {M ν A χ : ℝ} {F : Plane → ℝ} {g R : ℝ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}

theorem CriticalProfile.thm_main
    (h : CriticalProfile F) (H : Cutoff ρ) (hn : Tendsto size atTop atTop)
    (ha : 0 < a) (hd : 0 < d)
    (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
    (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2])
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d (1/2)) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam (Real.sqrt 2) (1/2) (mesh (size n))))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n)))
      ((K n).counterterm d (1/2)) A) :
    let ν := 1/(4*a)
    let χ := d^2/(6*a)
    let q := fun n => (K n).canonical (β n) (m n) (hv n) (hp n)
    CriticalPreparation H size K β m d (wickScale a d ν) ∧
    ∃ Φ, Wick.Canonical M a d ν A χ Φ ∧
      LatticeMoments H K q (wickScale a d ν) d (1/2) ∧
      RealLatticeWick H K q (wickScale a d ν) d (1/2) ∧
      EquilibriumConclusion K β ha (1/2) d q H M ν A χ Φ ∧
      (∀ π, EntropyBound q π → RealizableDynamics K β ha (1/2) π) ∧
      (∀ πD : ProbabilityMeasure TorusDist,
        klDiv πD.toMeasure (TorusDist.recover Φ).toMeasure ≠ ⊤ →
          ∃ π, EntropyBound q π ∧ InitialDistributions π K d (1/2) πD ∧
          (∀ n, ∀ᵐ σ ∂(π n).toMeasure, mag σ = m n) ∧
          Tendsto (fun n => klDiv (π n).toMeasure (q n).toMeasure)
            atTop (𝓝 (klDiv πD.toMeasure (TorusDist.recover Φ).toMeasure))) ∧
      ∀ π πD, InitialDistributions π K d (1/2) πD → EntropyBound q π →
        InitialConclusion K β ha (1/2) d q π πD H M ν A χ Φ := by
  have hg : 0 < Real.sqrt 2 := by positivity
  have ht : TemperatureRegime size K β a d (1/2) (moment2 F / (4*a*(Real.sqrt 2)^2)) A :=
    Or.inl ⟨rfl,hβ⟩
  constructor
  · simpa only [h.diffusion a] using
      h.toRadialProfile.critical_preparation h.smooth H hn ha hd hg hm hk hβ hv hp
  simpa only [h.diffusion a,coupling,if_true,true_implies] using
    Kawasaki.thm_main h.toRadialProfile h.smooth H hn ha hd hg hv hp hm hk ht

end Kawasaki

