import Kawasaki.EnergyRefine

/-! An event of full Wiener measure valid for all initial states and all compatible enhancements. -/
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

theorem EnergySolution.enhanced_iff (h : EnergySolution ht H M D ν A χ φ p w X)
    (hφ : StrictMono φ) (hψ : StrictMono ψ) (hn : 0 < ν) (hc : 0 < χ)
    (hz : LinearReference ht H M ν w Z) (hw : WickTriple D (φ ∘ ψ) Z W) :
    EnhancedEquation ht M ν A χ p Z W Y ↔ Y = X - Z := by
  have hh := h.refine hc hψ.tendsto_atTop
  have hu := hφ.comp hψ
  rw [hw.enhanced_iff hu.tendsto_atTop hc hz,eq_sub_iff_add_eq]
  constructor
  · rintro ⟨hs,he⟩
    obtain ⟨U,hU,_⟩ := hh.2
    have hb := (hU.linear_iff hz hn hc.le (Y+Z)).mpr (by
      rw [add_sub_cancel_right]; exact he)
    exact EnergySolution.unique ⟨hs,U,hU,hb⟩ hh hn hc.le hu
  intro he
  have hf := hh.linear hz hn hc.le
  rw [← he,add_sub_cancel_right] at hf
  rw [he]
  exact ⟨hh.1,hf⟩

theorem Evolution.enhanced_all_starts {σ : ℝ} (E : Evolution H M D ν A χ σ T) (hc : 0 < χ) :
    ∀ᵐ w ∂E.Q, ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ Z, LinearReference E.G.ht H M ν w Z →
      ∀ W : Fin 3 → Paths H T, WickTriple D (E.G.φ ∘ ψ) Z W → ∀ p Y,
        EnhancedEquation E.G.ht M ν A χ p Z W Y ↔ Y = E.run p w - Z := by
  filter_upwards [E.all_starts] with w hw ψ hψ Z hz W hW p Y
  exact ((hw p _).mpr rfl).enhanced_iff E.G.seq hψ E.G.hn hc hz hW

end Kawasaki.Energy

