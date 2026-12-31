import Kawasaki.InitialConclusion
import Kawasaki.DynamicalLimit
import Kawasaki.RealLattice
import Kawasaki.DualRadius

/-! thm:main. The only inputs are the profile, cutoff and microscopic scaling data.
Both regimes, every admissible starting law, all realizations, all finite horizons and s > 0. -/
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

def EntropyBound (q π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))) :=
  BoundedEntropy (Ω := fun n => Config (Grid (size n))) (fun n => (π n).toMeasure)
    (fun n => (q n).toMeasure)

def RealizableDynamics (K : ∀ n, Kac (Grid (size n))) (β : ℕ → ℝ)
    (ha : 0 < a) (b : ℝ) (π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))) :=
  ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (γ : ∀ n, Measure (Ω n))
    (_ : ∀ n, IsProbabilityMeasure (γ n)) (Z : ∀ n, ℝ → Ω n → Config (Grid (size n)))
    (ℓ : ∀ n, (heatArray K β ha b n).Schedule),
    (∀ n, Chain (ℓ n) (γ n) (Z n)) ∧
    (∀ n, (ℓ n).Runs 0) ∧ (∀ n, (γ n).map (Z n 0) = (π n).toMeasure)

theorem thm_main
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (H : Cutoff ρ)
    (hn : Tendsto size atTop atTop) (ha : 0 < a) (hd : 0 < d) (hg : 0 < g)
    (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
    (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2])
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (ht : TemperatureRegime size K β a d b (moment2 F / (4*a*g^2)) A) :
    let ν := moment2 F / (4*a*g^2)
    let χ := coupling a d b
    let q := fun n => (K n).canonical (β n) (m n) (hv n) (hp n)
    ∃ Φ, Wick.Canonical M a d ν A χ Φ ∧
      LatticeMoments H K q (wickScale a d ν) d b ∧
      (b = 1/2 → RealLatticeWick H K q (wickScale a d ν) d b) ∧
      EquilibriumConclusion K β ha b d q H M ν A χ Φ ∧
      (∀ π, EntropyBound q π → RealizableDynamics K β ha b π) ∧
      (∀ πD : ProbabilityMeasure TorusDist,
        klDiv πD.toMeasure (TorusDist.recover Φ).toMeasure ≠ ⊤ →
          ∃ π, EntropyBound q π ∧ InitialDistributions π K d b πD ∧
          (∀ n, ∀ᵐ σ ∂(π n).toMeasure, mag σ = m n) ∧
          Tendsto (fun n => klDiv (π n).toMeasure (q n).toMeasure)
            atTop (𝓝 (klDiv πD.toMeasure (TorusDist.recover Φ).toMeasure))) ∧
      ∀ π πD, InitialDistributions π K d b πD → EntropyBound q π →
        InitialConclusion K β ha b d q π πD H M ν A χ Φ := by
  have hb : 0 < b ∧ b < 1 := by
    rcases ht with ⟨rfl,_⟩|⟨hb,hb',_⟩
    · norm_num
    exact ⟨by linarith,hb'⟩
  have hν := h.diffusion_positive hf hn ha hg hd hb.1 hb.2 hk
  obtain ⟨Ω,mΩ,μ,hμ,X,hx,Φ,hΦ,hr⟩ := dynamical_limit h hf H hn ha hd hg hv hp hm hk ht
  have hc : 0 ≤ coupling a d b := by unfold coupling; split <;> positivity
  have hmom := h.lattice_moments hf H hn ha hd hg hv hp hm hk ht
  refine ⟨Φ,hΦ,hmom,?_,hr.canonical_limit hd hν hc,?_,?_,
    fun _ _ hi he => hr.prescribed_limit hd hν hc hi he⟩
  · intro hcrit
    subst b
    intro s hs p hp' j hj
    rcases ht with ⟨_,hβ⟩ | ⟨hb',_⟩
    · exact ((h.critical_estimates hf H hn ha hd hg hm hk hβ hv hp s hs p hp').2 j hj).2
    exact (lt_irrefl _ hb').elim
  · intro π he
    obtain ⟨γ,hγ,Z,ℓ,hz,hl,hi⟩ := Equilibrium.InitialBound.dynamics (hx := hx) (π := π) he
    exact ⟨Ω,mΩ,γ,hγ,Z,ℓ,hz,hl,hi⟩
  · intro πD hfin
    obtain ⟨π,_,_,_,_,_,_,_,_,_,_,_,hsec,hb',hi,hk',_⟩ := hr.realize_distributions hfin
    exact ⟨π,hb',hi,hsec,hk'⟩
end Kawasaki

