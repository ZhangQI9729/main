import Kawasaki.EnergyShiftNoise

/-! The energy equation for Y, with v = M + Y and the OU process Z. -/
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

structure ShiftedEquation (ht : 0 ≤ T) (ρ : Plane → ℝ) (M D ν A χ : ℝ) (φ : ℕ → ℕ)
    (p : Phase) (Z Y : Trajectory T) : Prop where
  start : Y ⟨0,le_rfl,ht⟩ = p - Z ⟨0,le_rfl,ht⟩
  energy : FiniteEnergy ht ρ χ Y
  equation : ∃ F : RealMode → Lp ℝ 1 (timeLaw T), ShiftLimit ht ρ D M φ Y Z F ∧
    ∀ i s, weakNoise ht ν A χ i s Y (F i) = forcing ht A i s Z

theorem LinearReference.shifted_iff (hz : LinearReference ht H M ν w Z) (hc : 0 < χ) :
    ShiftedEquation ht ρ M D ν A χ φ p Z Y ↔
      Solves ht ρ M D ν A χ φ p w (Y+Z) ∧ FiniteEnergy ht ρ χ Y := by
  have hs : Y ⟨0,le_rfl,ht⟩ = p - Z ⟨0,le_rfl,ht⟩ ↔
      (Y+Z) ⟨0,le_rfl,ht⟩ = p := eq_sub_iff_add_eq
  have hw (F : RealMode → Lp ℝ 1 (timeLaw T)) (i : RealMode) (s : Window T) :
      weakNoise ht ν A χ i s (Y+Z) (F i) = w i s ↔
        weakNoise ht ν A χ i s Y (F i) = forcing ht A i s Z := by
    rw [weakNoise_split,hz.weak]
    constructor <;> intro h <;> linarith
  let G := fun i => renormalized ht ρ D M χ φ i (Y+Z)
  constructor
  · rintro ⟨h,he,F,hf,heq⟩
    have hg : G = F := by
      funext i
      exact (if_neg hc.ne').trans ((shiftLimit_iff.mp hf i).limUnder_eq)
    subst F
    exact ⟨⟨hs.mp h,fun _ => shiftLimit_iff.mp hf,fun i s => (hw G i s).mpr (heq i s)⟩,he⟩
  rintro ⟨h,he⟩
  exact ⟨hs.mpr h.start,he,G,shiftLimit_iff.mpr (h.cubic hc),
    fun i s => (hw G i s).mp (h.equation i s)⟩

end Kawasaki.Energy

