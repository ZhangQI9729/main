import Kawasaki.EnergyEnhancedEquation

/-! Passing to a deterministic refinement preserves the pathwise energy equation. -/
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

theorem Ready.refine (h : Ready M D χ T φ P Q) (hψ : Tendsto ψ atTop atTop) :
    Ready M D χ T (φ ∘ ψ) P Q := by
  obtain ⟨C,hC⟩ := h.sq
  exact ⟨h.cont,h.mass,h.cube,h.real,⟨C,hψ.eventually hC⟩,h.res.comp hψ⟩

theorem Reference.refine (h : Reference ht H M D ν A χ φ w X) (hψ : Tendsto ψ atTop atTop) :
    Reference ht H M D ν A χ (φ ∘ ψ) w X := by
  obtain ⟨P,Q,hp,he,hw⟩ := h
  exact ⟨P,Q,hp.refine hψ,he,hw⟩

theorem Solves.refine (h : Solves ht ρ M D ν A χ φ p w X) (hc : 0 < χ)
    (hψ : Tendsto ψ atTop atTop) :
    Solves ht ρ M D ν A χ (φ ∘ ψ) p w X := by
  have he (i) : renormalized ht ρ D M χ (φ ∘ ψ) i X = renormalized ht ρ D M χ φ i X := by
    rw [renormalized,if_neg hc.ne']
    exact ((h.cubic hc i).comp hψ).limUnder_eq
  refine ⟨h.start,fun _ i => ?_,fun i s => ?_⟩
  · rw [he]; exact (h.cubic hc i).comp hψ
  rw [he]; exact h.equation i s

theorem EnergySolution.refine (h : EnergySolution ht H M D ν A χ φ p w X)
    (hc : 0 < χ) (hψ : Tendsto ψ atTop atTop) :
    EnergySolution ht H M D ν A χ (φ ∘ ψ) p w X := by
  obtain ⟨h₁,Y,h₂,h₃⟩ := h
  exact ⟨h₁.refine hc hψ,Y,h₂.refine hψ,h₃⟩

end Kawasaki.Energy

