import Kawasaki.CriticalReduction
import Kawasaki.CriticalStatic

/-! The critical case of thm:main. The lattice moment estimates and
Wick approximation are consequences, not arguments, of this theorem. -/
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

theorem critical_main
    (hc : ∀ n, Equilibrium (K n) (β n) (m n) ha (1/2) (μ n) (X n))
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (H : Cutoff ρ)
    (hn : Tendsto size atTop atTop) (hd : 0 < d) (hg : 0 < g)
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d (1/2)) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n)))
      ((K n).counterterm d (1/2)) A) :
    let ν := moment2 F / (4*a*g^2)
    let χ := d^2/(6*a)
    ∃ Φ, Wick.Canonical M a d ν A χ Φ ∧ MainResult hc H d M ν A χ Φ := by
  obtain ⟨hX,hw⟩ := h.critical_preparation hf H hn ha hd hg hm hk hβ
    (fun n => (hc n).valid) (fun n => (hc n).parity)
  apply critical_of_static hc h hf H hn hd hg hm hk hβ hX (hw 3 le_rfl).1
  intro q hq
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
  exact (hw q (by omega)).2

end Equilibrium
end Kawasaki
