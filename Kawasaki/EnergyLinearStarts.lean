import Kawasaki.EnergyConvolutionReference

/-! For almost every driving path the same flow solves the energy equation relative to every linear reference. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}

theorem Evolution.linear_all_starts {σ : ℝ} (E : Evolution H M D ν A χ σ T) :
    ∀ᵐ w ∂E.Q, ∀ (Z : Trajectory T), LinearReference E.G.ht H M ν w Z →
      ∀ (p : Phase) (X : Trajectory T),
        Solves E.G.ht ρ M D ν A χ E.G.φ p w X ∧ FiniteEnergy E.G.ht ρ χ (X-Z) ↔
          X = E.run p w := by
  filter_upwards [E.all_starts] with w hw Z hz p X
  rw [← hw]
  refine ⟨fun he => ?_,fun he => ⟨he.1,he.linear hz E.G.hn E.G.hc⟩⟩
  obtain ⟨Y,hy,_⟩ := ((hw p (E.run p w)).mpr rfl).2
  exact ⟨he.1,Y,hy,(hy.linear_iff hz E.G.hn E.G.hc X).mpr he.2⟩

end Kawasaki.Energy

