import Kawasaki.Manuscript
import Kawasaki.NormalizedProfile
import Kawasaki.Sectors

/-! Non-vacuity for each exponent in the stable regime, at every admissible diffusion, mass and temperature. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem Asymptotics
variable {a d b ν A : ℝ}

theorem stable_instance (M : ℝ) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν)
    (hb : 1/2 < b) (hb' : b < 1) (hA : A < 4*Real.pi^2*ν) :
    ∃ (ρ : Plane → ℝ) (H : Cutoff ρ) (F : Plane → ℝ) (_ : CriticalProfile F) (g : ℝ)
      (size : ℕ → ℕ) (K : ∀ n, Kac (Grid (size n))) (m : ℕ → ℤ)
      (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
      (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]),
    let β n := 1 + 2*A*accel a b (mesh (size n))/(mesh (size n))^2
    let q := fun n => (K n).canonical (β n) (m n) (hv n) (hp n)
    0 < g ∧ moment2 F/(4*a*g^2) = ν ∧ Tendsto size atTop atTop ∧
    Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M) ∧
    (∀ n, (K n).Sampled F (rangeParam g b (mesh (size n)))) ∧
    TemperatureRegime size K β a d b ν A ∧
    ∃ Φ, Wick.Canonical M a d ν A 0 Φ ∧
      LatticeMoments H K q (wickScale a d ν) d b ∧
      EquilibriumConclusion K β ha b d q H M ν A 0 Φ ∧
      (∀ π, EntropyBound q π → RealizableDynamics K β ha b π) ∧
      (∀ πD : ProbabilityMeasure TorusDist,
        klDiv πD.toMeasure (TorusDist.recover Φ).toMeasure ≠ ⊤ →
          ∃ π, EntropyBound q π ∧ InitialDistributions π K d b πD ∧
          (∀ n, ∀ᵐ σ ∂(π n).toMeasure, mag σ = m n) ∧
          Tendsto (fun n => klDiv (π n).toMeasure (q n).toMeasure)
            atTop (𝓝 (klDiv πD.toMeasure (TorusDist.recover Φ).toMeasure))) ∧
      ∀ π πD, InitialDistributions π K d b πD → EntropyBound q π →
        InitialConclusion K β ha b d q π πD H M ν A 0 Φ := by
  obtain ⟨ρ,H⟩ := smooth_cutoff_exists
  have h := CriticalProfile.witness_profile
  let g := Real.sqrt (2/(4*a*ν))
  have hg : 0 < g := by unfold g; positivity
  have he : moment2 CriticalProfile.witness / (4*a*g^2) = ν := by
    rw [h.second,show g^2 = 2/(4*a*ν) from Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨N,K,m,hn,hv,hp,h₀,hk⟩ := h.toRadialProfile.sampled_sectors M hd hg (by linarith) hb'
  let β n := 1 + 2*A*accel a b (mesh (N n))/(mesh (N n))^2
  have ht : TemperatureRegime N K β a d b ν A := by
    refine Or.inr ⟨hb,hb',hA,?_⟩
    simp only [β,sub_self]
    exact isLittleO_zero _ _
  refine ⟨ρ,H,_,h,g,N,K,m,hv,hp,hg,he,hn,h₀,hk,ht,?_⟩
  have hmain := thm_main h.toRadialProfile h.smooth H hn ha hd hg hv hp h₀
    (Eventually.of_forall hk) (he.symm ▸ ht : TemperatureRegime N K β a d b
      (moment2 CriticalProfile.witness / (4*a*g^2)) A)
  simpa only [he,coupling,if_neg (ne_of_gt hb),ne_of_gt hb,false_implies,true_and] using hmain

end Kawasaki

