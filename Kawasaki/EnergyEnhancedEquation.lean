import Kawasaki.EnergyDriftLimit

/-! The weak shifted equation expressed entirely through the three limiting powers. No cutoff occurs in its definition. -/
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
variable {a d : ℝ} {φ₁ : ℕ → ℕ}
variable {W : Fin 3 → Paths H T} {j : Fin 3}

structure EnhancedEquation (ht : 0 ≤ T) (M ν A χ : ℝ) (p : Phase) (Z : Trajectory T)
    (W : Fin 3 → Paths H T) (Y : Trajectory T) : Prop where
  start : Y ⟨0,le_rfl,ht⟩ = p - Z ⟨0,le_rfl,ht⟩
  energy : FiniteEnergy ht ρ χ Y
  drift : ∀ i, Integrable (shiftedDrift ht M W i Y) (timeLaw T)
  equation : ∀ i (s : Window T),
    amplitudes (Y s) i - amplitudes (Y ⟨0,le_rfl,ht⟩) i -
      (∫ t, linearPart ν A i (unfoldPath ht Y t) ∂timeLaw s) +
      χ*rate i*(∫ t, shiftedDrift ht M W i Y t ∂timeLaw s) = forcing ht A i s Z

theorem WickTriple.enhanced_iff (hw : WickTriple D φ Z W)
    (hφ : Tendsto φ atTop atTop) (hc : 0 < χ) (hz : LinearReference ht H M ν w Z) :
    EnhancedEquation ht M ν A χ p Z W Y ↔
      Solves ht ρ M D ν A χ φ p w (Y+Z) ∧ FiniteEnergy ht ρ χ Y := by
  have hs : Y ⟨0,le_rfl,ht⟩ = p - Z ⟨0,le_rfl,ht⟩ ↔
      (Y+Z) ⟨0,le_rfl,ht⟩ = p := eq_sub_iff_add_eq
  have he (hy : FiniteEnergy ht ρ χ Y) (i : RealMode) (s : Window T) :
      weakNoise ht ν A χ i s (Y+Z) (Energy.renormalized ht ρ D M χ φ i (Y+Z)) = w i s ↔
      amplitudes (Y s) i - amplitudes (Y ⟨0,le_rfl,ht⟩) i -
        (∫ t, linearPart ν A i (unfoldPath ht Y t) ∂timeLaw s) +
        χ*rate i*(∫ t, shiftedDrift ht M W i Y t ∂timeLaw s) = forcing ht A i s Z := by
    rw [weakNoise_split,hz.weak,hw.renormalized hy hc hφ,weakNoise,packed_prefix s.property.2]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    refine ⟨⟨hs.mp h.start,fun _ i => ?_,fun i s => (he h.energy i s).mpr (h.equation i s)⟩,
      h.energy⟩
    rw [hw.renormalized h.energy hc hφ]
    exact (hw.drift_limit h.energy hc hφ M i).conv
  rintro ⟨h,hy⟩
  exact ⟨hs.mpr h.start,hy,fun i => (hw.drift_limit hy hc hφ M i).target,
    fun i s => (he hy i s).mp (h.equation i s)⟩

end Kawasaki.Energy

