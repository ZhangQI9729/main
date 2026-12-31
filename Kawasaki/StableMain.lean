import Kawasaki.MainResult
import Kawasaki.StableLaw
import Kawasaki.StableMarginal
import Kawasaki.StableMoments

/-! Global dynamical and canonical equilibrium limits, stable case.
The limiting probability measure is specified by all its real modes.
No input on a limiting field or on microscopic moments is assumed. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ContDiff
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

theorem stable_main
    (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (H : Cutoff ρ)
    (hn : Tendsto size atTop atTop) (hd : 0 < d) (hg : 0 < g)
    (hb : 1/2 < b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A)) (hA : A < 4*Real.pi^2*(moment2 F / (4*a*g^2))) :
    let ν := moment2 F / (4*a*g^2)
    MainResult hx H d M ν A 0 (OU.gaussianField M a d ν A) := by
  let ν := moment2 F / (4*a*g^2)
  have hX := h.stable_moments hf H hn ha hg hd hb hb' hk ht hA hm
    (Eventually.of_forall fun n => (K n).gibbs_sum (β n) (m n) (hx n).valid (hx n).parity)
  have he := FieldEstimates.stable h hf hn hd hg hx hm hb hb' hk ht hX
  have hν := h.diffusion_positive hf hn ha hg hd (by linarith : 0 < b) hb' hk
  exact main_of_estimates he (OU.pathwise_field H M ν A ha hd) (OU.unique_law H M ν A ha hd)
    (OU.stationary_marginal H M ha hd hν hA)

end Equilibrium
end Kawasaki
