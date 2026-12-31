import Kawasaki.MildForward

/-! A single constant for the coordinate differences of an annular symbol with its uniform gap. -/
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

variable {P g : Plane → ℝ} {c d γ : ℝ} {L : ℝ} {m : ℕ}
open scoped ComplexConjugate

structure GapSymbol (P g : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ P
  smoothRate : ContDiff ℝ ∞ g
  box : ∀ x, P x ≠ 0 → ‖x‖ ≤ 2
  gap : ∀ x, P x ≠ 0 → 1/32 ≤ g x

theorem GapSymbol.support (h : GapSymbol P g) (t : ℝ) :
    ∀ x, damp P g t x ≠ 0 → ‖x‖ ≤ 2 := fun x hx => h.box x (left_ne_zero_of_mul hx)

theorem GapSymbol.axes (h : GapSymbol P g) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 2, ∀ γ : ℝ, 0 < γ → ∀ x,
      |forward (γ • unitVector i) (damp P g t) m x| ≤ C*γ^m := by
  have hh (i : Fin 2) := damp_forward h.smooth h.smoothRate h.box h.gap (unitVector i)
    m (by norm_num : (0:ℝ) < 1/32)
  obtain ⟨A,hA,ha⟩ := hh 0
  obtain ⟨B,_,hb⟩ := hh 1
  simp only [neg_zero,zero_mul,exp_zero,mul_one] at ha hb
  refine ⟨max A B,hA.trans_le (le_max_left _ _),fun t ht i γ hγ x => ?_⟩
  fin_cases i
  · exact (ha _ ht _ hγ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact (hb _ ht _ hγ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem diff_mem {J : ℝ} (hr : ∀ x, P x ≠ 0 → ‖x‖ ≤ 2) (hJ : 1 ≤ J) (i : Fin 2) (m : ℕ) (k : Frequency)
    (hk : forward (axisIndex i) (cutSymbol P J) m k ≠ 0) : k ∈ enlargedBox J m := by
  have hp : 0 < J := by linarith
  have hv : ‖J⁻¹ • unitVector i‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0<J⁻¹), unitVector_norm, mul_one]
    exact inv_le_one_of_one_le₀ hJ
  rw [cut_forward] at hk
  apply mem_freqBox.mpr
  apply point_in_box (by positivity : 0 < J⁻¹)
  apply (forward_support hr hv m _ hk).trans
  rw [le_inv_mul_iff₀ hp]
  exact Nat.le_ceil _


end Kawasaki.Comparison

