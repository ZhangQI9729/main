import Kawasaki.FieldTransfer
import Kawasaki.Manuscript
import Kawasaki.PhysicalIntegrated

/-! l:entropy-transfer (ii)–(iii), with no limit assumption on the initial laws, on arbitrary probability spaces. -/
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
    {π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))}
    {T : ℝ} {Λ : ℕ → Type} [∀ n, MeasurableSpace (Λ n)] {γ : ∀ n, Measure (Λ n)}
    [∀ n, IsProbabilityMeasure (γ n)] {Z : ∀ n, ℝ → Λ n → Config (Grid (size n))}
    {ℓ : ∀ n, (heatArray K β ha b n).Schedule}

theorem RadialProfile.entropy_transfer
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (H : Cutoff ρ)
    (hn : Tendsto size atTop atTop) (hd : 0 < d) (hg : 0 < g)
    (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
    (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2])
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (ht : TemperatureRegime size K β a d b (moment2 F / (4*a*g^2)) A)
    (hb : EntropyBound (fun n => (K n).canonical (β n) (m n) (hv n) (hp n)) π)
    (hz : ∀ n, Chain (ℓ n) (γ n) (Z n))
    (hr : ∀ n, (ℓ n).Runs 0) (hi : ∀ n, (γ n).map (Z n 0) = (π n).toMeasure) (hT : 0 ≤ T) :
    let ν := moment2 F / (4*a*g^2)
    (∀ s : ℝ, 0 < s →
      TightFamily γ (fun n => (hz n).window T (observedField H (-s) K d b n))) ∧
    LatticeBracket γ Z K β ha d b T ∧
    ∀ (p : Probe) (δ : ℝ), 0 < δ →
      Tendsto (fun J => limsup (fun n => (γ n).real {w | δ < peak (occupation (Z n)
        ((K n).generatorError ρ (wickScale a d ν) (β n) ha d b ν A (coupling a d b)
          p.support p.z J) 0) 0 T w}) atTop) atTop (𝓝 0) := by
  intro ν
  obtain ⟨Ω,mΩ,μ,hμ,X,hx,_⟩ := dynamical_limit h hf H hn ha hd hg hv hp hm hk ht
  have he := Equilibrium.model_estimates hx h hf H hn hd hg hm hk ht
  obtain ⟨h1,h2,h3⟩ := he.transfer (π := π) hb hz hr hi hT
  refine ⟨h1,h2,fun p δ hδ => ?_⟩
  let err (i : ℕ × ℕ) := (K i.2).generatorError ρ (wickScale a d ν) (β i.2)
    ha d b ν A (coupling a d b) p.support p.z i.1
  exact iter_limsup (u := fun i => (γ i.2).real {w | δ < peak (occupation (Z i.2)
      (err i) 0) 0 T w}) (fun _ => measureReal_nonneg)
    (fun _ hε => eventually_curry_iff.mp ((h3 p δ hδ).eventually (ge_mem_nhds hε)))

end Kawasaki

