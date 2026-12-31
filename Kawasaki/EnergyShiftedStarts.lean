import Kawasaki.EnergyShiftEquation

/-! Proposition on uniqueness, step 1. A single event works for every initial state. -/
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

theorem Evolution.shifted_all_starts {σ : ℝ} (E : Evolution H M D ν A χ σ T) (hc : 0 < χ) :
    ∀ᵐ w ∂E.Q, ∀ (Z : Trajectory T), LinearReference E.G.ht H M ν w Z →
      ∀ (p : Phase) (Y : Trajectory T),
        ShiftedEquation E.G.ht ρ M D ν A χ E.G.φ p Z Y ↔ Y = E.run p w - Z := by
  filter_upwards [E.linear_all_starts] with w hw Z hz p Y
  have hh := hw Z hz p (Y+Z)
  rw [add_sub_cancel_right] at hh
  rw [hz.shifted_iff hc,hh,eq_sub_iff_add_eq]

theorem Evolution.shifted_unique {σ : ℝ} (E : Evolution H M D ν A χ σ T) (hc : 0 < χ) :
    ∀ᵐ w ∂E.Q, ∀ (Z : Trajectory T), LinearReference E.G.ht H M ν w Z →
      ∀ p, ∃! Y, ShiftedEquation E.G.ht ρ M D ν A χ E.G.φ p Z Y := by
  filter_upwards [E.shifted_all_starts hc] with w hw Z hz p
  exact ⟨_,(hw Z hz p _).mpr rfl,fun Y => (hw Z hz p Y).mp⟩

end Kawasaki.Energy

