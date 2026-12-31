import Kawasaki.NormalizedMain
import Kawasaki.Sectors

/-! Non-vacuity for every mass and every critical temperature parameter. -/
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

theorem critical_instance (M A : ℝ) (ha : 0 < a) (hd : 0 < d) :
    ∃ (ρ : Plane → ℝ) (H : Cutoff ρ) (F : Plane → ℝ) (_ : CriticalProfile F)
      (size : ℕ → ℕ) (K : ∀ n, Kac (Grid (size n))) (m : ℕ → ℤ)
      (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
      (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]),
    let β n := criticalBeta (mesh (size n)) (accel a (1/2) (mesh (size n)))
      (amplitude d (1/2) (mesh (size n))) ((K n).counterterm d (1/2)) A
    let ν := 1/(4*a)
    let χ := d^2/(6*a)
    let q := fun n => (K n).canonical (β n) (m n) (hv n) (hp n)
    Tendsto size atTop atTop ∧
    Tendsto (fun n => sectorMass (size n) (m n) d (1/2)) atTop (𝓝 M) ∧
    (∀ n, (K n).Sampled F (rangeParam (Real.sqrt 2) (1/2) (mesh (size n)))) ∧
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
  obtain ⟨ρ,H⟩ := smooth_cutoff_exists
  have h := CriticalProfile.witness_profile
  obtain ⟨N,K,m,hn,hv,hp,h₀,hk⟩ := h.toRadialProfile.sampled_sectors M hd
    (by positivity : 0 < Real.sqrt 2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  exact ⟨ρ,H,_,h,N,K,m,hv,hp,hn,h₀,hk,h.thm_main (A := A) H hn ha hd hv hp h₀
    (Eventually.of_forall hk) (Eventually.of_forall fun _ => rfl)⟩

end Kawasaki

