import Kawasaki.EnergyUpperConversion

/-! Local a priori estimate for every shifted energy solution up to any deterministic or pathwise time. -/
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

theorem enhanced_bound (H : Cutoff ρ) (ht : 0 ≤ T) (hn : 0 < ν) (hc : 0 < χ)
    (M A U : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {D : ℝ} {φ : ℕ → ℕ} {p : Phase} {X Z : Trajectory T}
      {W : Fin 3 → Paths H T}, WickTriple D φ Z W → Tendsto φ atTop atTop →
      EnhancedEquation ht M ν A χ p Z W X →
      ∀ t : Window T, (∀ j s, s ≤ t → ‖W j s‖ ≤ U) →
        ‖shorten t.property.2 X‖^2 + gradTime ht X t + fourthTime ht ρ X t ≤
          K * (1 + ‖X ⟨0,le_rfl,ht⟩‖^2) := by
  obtain ⟨C,hd⟩ := dual_exists H
  refine ⟨energyFactor C ν A χ (cap M U) T,energyFactor_pos ht hn hc _ _ _,?_⟩
  intro D φ p X Z W hw hφ hx t hu
  have h := t.property
  have hu' : 0 ≤ U := (norm_nonneg _).trans (hu 0 t le_rfl)
  have hW : ‖fun j => shorten h.2 (W j)‖ ≤ U := by
    refine (pi_norm_le_iff_of_nonneg hu').mpr fun j =>
      (ContinuousMap.norm_le _ hu').mpr fun s => hu j (includeTime h.2 s) ?_
    exact s.property.2
  have he := (hx.shorten_to h.1 h.2).upper_bound hd hn hc (hw.shorten_to h.2) hφ hW
  rw [shorten_gradient ht h.1 h.2,shorten_fourth ht h.1 h.2] at he
  exact upper_conversion h.1 hn hc (sq_nonneg _) he.1
    (gradTime_nn _ _ _) (fourthTime_nn _ _ _ _) he.2 h.2

end Kawasaki.Energy

