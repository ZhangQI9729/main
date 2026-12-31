import Kawasaki.ObservationLaw

/-! Critical branch of thm:main, reduced to the indicated microscopic
one-time estimates. No hypothesis on the limiting law or the SPDE is
needed. The estimates are separate mathematical obligations. -/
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

namespace Equilibrium


theorem critical_of_estimates (h : FieldEstimates hx H d M ν A χ) (hd : 0 < d)
    (hν : 0 < ν) (hχ : 0 < χ) :
    ∃ Φ, Wick.Canonical M a d ν A χ Φ ∧ MainResult hx H d M ν A χ Φ := by
  obtain ⟨Φ,⟨hg,hs⟩,_⟩ := Wick.identification H M A ha hd hν (Or.inl hχ)
  exact ⟨Φ,hg,main_of_estimates h (Comparison.critical_pathwise H M a d A hν hχ.ne')
    (Comparison.critical_unique H M A ha hd hν hχ.ne') hs⟩

theorem critical_of_static
    (hc : ∀ n, Equilibrium (K n) (β n) (m n) ha (1/2) (μ n) (X n))
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (H : Cutoff ρ)
    (hn : Tendsto size atTop atTop) (hd : 0 < d) (hg : 0 < g)
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d (1/2)) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n)))
      ((K n).counterterm d (1/2)) A)
    (hX : extendedMoments H size K β m (fun n => (K n).gridX d (1/2)))
    (hV : extendedMoments H size K β m
      (fun n => (K n).gridWick d (1/2) ((K n).counterterm d (1/2)) 3))
    (hw : ∀ r ∈ ({2,3} : Set ℕ), StaticApproximation H size K β m
      (wickScale a d (moment2 F / (4*a*g^2))) d (1/2) (fun n => (K n).counterterm d (1/2)) r) :
    let ν := moment2 F / (4*a*g^2)
    let χ := d^2/(6*a)
    ∃ Φ, Wick.Canonical M a d ν A χ Φ ∧ MainResult hc H d M ν A χ Φ := by
  have he := FieldEstimates.critical h hf hn hd hg hc hm hk hβ hX hV hw
  have hν := h.diffusion_positive hf hn ha hg hd (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) hk
  exact critical_of_estimates he hd hν (by positivity)

end Equilibrium
end Kawasaki

