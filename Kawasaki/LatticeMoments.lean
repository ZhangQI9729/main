import Kawasaki.CanonicalLp
import Kawasaki.Preparation

/-! l:mom as integrals and extended Lᵖ norms under the same canonical probabilities as the path theorem. -/
open MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki
variable {a d b s p D : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β C : ℕ → ℝ} {m : ℕ → ℤ}
    {f : ∀ n, Config (Grid (size n)) → Grid (size n) → ℝ} {j : ℕ}
    {M A : ℝ} {F : Plane → ℝ} {g R : ℝ}

def LatticeMoments (H : Cutoff ρ) (K : ∀ n, Kac (Grid (size n)))
    (π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))) (D d b : ℝ) :=
  ∀ s : ℝ, 0 < s → ∀ p : ℝ, 1 ≤ p →
    (∃ C : ℝ, 0 < C ∧ ∀ n, (∫ σ, ‖extendField H (-s) ((K n).gridX d b σ)‖^p
      ∂(π n).toMeasure) ≤ C) ∧
    (b = 1/2 → ∀ j : ℕ, j ≤ 3 →
      (∃ C : ℝ, 0 < C ∧ ∀ n, (∫ σ, ‖extendField H (-s)
        ((K n).gridWick d b ((K n).counterterm d b) j σ)‖^p ∂(π n).toMeasure) ≤ C) ∧
      Tendsto (fun J => limsup (fun n => eLpNorm
        (fun σ => extendField H (-s) ((K n).wickError ρ D d b ((K n).counterterm d b) j J σ))
        (ENNReal.ofReal p) (π n).toMeasure) atTop) atTop (𝓝 0))

theorem RadialProfile.lattice_moments
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (H : Cutoff ρ)
    (hn : Tendsto size atTop atTop) (ha : 0 < a) (hd : 0 < d) (hg : 0 < g)
    (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
    (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2])
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (ht : TemperatureRegime size K β a d b (moment2 F / (4*a*g^2)) A) :
    LatticeMoments H K (fun n => (K n).canonical (β n) (m n) (hv n) (hp n))
      (wickScale a d (moment2 F / (4*a*g^2))) d b := by
  intro s hs p hr
  obtain ⟨hx,hw⟩ := h.mom hf H hn ha hd hg hv hp hm hk ht
  constructor
  · simpa only [Kac.canonical_integral] using hx s hs p hr
  intro hb j hj
  refine ⟨?_,?_⟩
  · simpa only [Kac.canonical_integral] using (hw hb j hj).1 s hs p hr
  subst b
  rcases ht with ⟨_,hβ⟩ | ⟨h',_⟩
  · exact ((h.critical_preparation hf H hn ha hd hg hm hk hβ hv hp).2 j hj).2.elp_limit hv hp hs hr
  exact (lt_irrefl _ h').elim

end Kawasaki

