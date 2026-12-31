import Kawasaki.Equilibrium

/-! §6, l:covariation (e:brconv). True predictable compensators of the
field martingales. The moment input is e:prep0 for X alone. -/
open MeasureTheory Finset Filter
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
open Kac JumpSystem

namespace Equilibrium
variable {F P ρ : Plane → ℝ} {hρ : Cutoff ρ} {g b a d R T : ℝ} {ha : 0 < a}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}

theorem covariation (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F)
    (hP : AnnularProfile P) (hp : ContDiff ℝ ∞ P) (hn : Tendsto size atTop atTop)
    (hd : 0 < d) (hg : 0 < g) (hb : 1/2 ≤ b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (hβ : ThermalTemperature size β g b)
    (hX : extendedMoments hρ size K β m (fun n => (K n).gridX d b))
    (hT : 0 ≤ T) (s t : Finset Frequency) (z w : Spectrum) :
    Tendsto (fun n => ∫ u, peak (fun r v =>
      ((K n).gridHeat (β n) ha b).compensator (X n) ((K n).observable d b s z)
        ((K n).observable d b t w) 0 r v - r*(1/(a*d^2)*gradientPair s t z w))
      0 T u ^ 2 ∂μ n) atTop (𝓝 0) := by
  obtain ⟨ζ,hz,hz',_⟩ := loss_choice hb
  obtain ⟨_,_,_,_,_,he⟩ := sampled_lattice h hf hP hp hn ha hd hg hb hb' hz hz' hk hβ
    (hX.maximum hg hd)
  apply compensator_limit hx hT
  exact he.bracket_limit ha s t z w (h.low hn ha hg (by linarith) hb' hk (s ∪ t))
    (Eventually.of_forall fun n => (K n).gibbs_sum _ _ (hx n).valid (hx n).parity)

end Equilibrium
end Kawasaki
