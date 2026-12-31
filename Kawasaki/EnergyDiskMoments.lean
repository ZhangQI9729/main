import Kawasaki.EnergyDiskConvergence

/-! Decomposition of the growth factor into the two required time moments, of orders sixteen and eight. -/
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
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}
variable {k : Frequency} {V : ℝ}

def diskMoment (ht : 0 ≤ T) (H : Cutoff ρ) (D M : ℝ) (m l n : ℕ) (Y : Trajectory T) :=
  ∫ t, ‖diskBlock H D M m n (unfoldPath ht Y t)‖^l ∂timeLaw T

theorem diskRate_eq (H : Cutoff ρ) (C D M ν A χ : ℝ) (n : ℕ) (p : Phase) :
    diskRate H C D M ν A χ n p = (8/ν*A^2 + multCost C ν χ) +
      (multCost C ν χ * (quadCost*H.smoothC)^16) * ‖diskBlock H D M 1 n p‖^16 +
      (multCost C ν χ * quadCost^8) * ‖diskBlock H D M 2 n p‖^8 := by
  unfold diskRate Energy.factor fieldSize penalty multCost
  ring

theorem diskBudget_eq (ht : 0 ≤ T) (H : Cutoff ρ) (C D M ν A χ : ℝ) (n : ℕ)
    (Y : Trajectory T) :
    diskBudget ht H C D M ν A χ n Y =
      T*(8/ν*A^2 + multCost C ν χ) +
      (multCost C ν χ*(quadCost*H.smoothC)^16) * diskMoment ht H D M 1 16 n Y +
      (multCost C ν χ*quadCost^8) * diskMoment ht H D M 2 8 n Y := by
  have h₁ := (time_int (((diskBlock_cont H D M 1 n).comp (unfold_cont ht Y)).norm.pow 16)
    T).const_mul (multCost C ν χ*(quadCost*H.smoothC)^16)
  have h₂ := (time_int (((diskBlock_cont H D M 2 n).comp (unfold_cont ht Y)).norm.pow 8)
    T).const_mul (multCost C ν χ*quadCost^8)
  have h₀ : Integrable (fun _ => 8/ν*A^2 + multCost C ν χ) (timeLaw T) := integrable_const _
  simp_rw [diskBudget,accum,diskRate_eq,diskMoment]
  erw [integral_add (h₀.add h₁) h₂]
  simp only [Pi.add_apply]
  rw [integral_add h₀ h₁,integral_const_mul,integral_const_mul,time_const ht]
  rfl

theorem diskBudget_bounded (ht : 0 ≤ T) (H : Cutoff ρ) (C D M ν A χ : ℝ)
    (h₁ : Tendsto (fun j => diskMoment ht H D M 1 16 (φ j) Y) atTop (𝓝 K))
    (h₂ : Tendsto (fun j => diskMoment ht H D M 2 8 (φ j) Y) atTop (𝓝 L)) :
    ∃ B, ∀ᶠ j in atTop, diskBudget ht H C D M ν A χ (φ j) Y ≤ B := by
  have h := ((h₁.const_mul (multCost C ν χ*(quadCost*H.smoothC)^16)).const_add
    (T*(8/ν*A^2 + multCost C ν χ))).add (h₂.const_mul (multCost C ν χ*quadCost^8))
  obtain ⟨B,hB⟩ := h.isBoundedUnder_le
  exact ⟨B,(eventually_map.mp hB).mono fun j hj => by rw [diskBudget_eq ht H]; exact hj⟩

end Kawasaki.Energy

