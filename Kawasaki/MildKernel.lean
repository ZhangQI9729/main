import Kawasaki.MildMultiplier

/-! An annular L¹ bound uniform in time and scale. -/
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

namespace GapSymbol
variable (h : GapSymbol P g)
include h

theorem damped_box (t : ℝ) : BoxSymbol (damp P g t) := ⟨h.support t⟩

theorem kernel_L1 :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ J : ℝ, 1 ≤ J →
      (∫ v, ‖smoothKernel (damp P g t) J v‖ ∂haarTorus) ≤ C := by
  obtain ⟨C,hC,hk⟩ := h.kernel_decay 3
  refine ⟨C*264,by positivity,?_⟩
  have hb (t : ℝ) (ht : 0 ≤ t) (J : ℝ) (hJ : 1 ≤ J) (N : ℕ) (hn : J * mesh N ≤ 1) (v : Torus) :
      mesh N^2 * ∑ y : Grid N, ‖smoothKernel (damp P g t) J (v-gridPoint y)‖ ≤ C*264 := by
    have hh (y : Grid N) := hk t ht J hJ (v-gridPoint y)
    simp only [mul_div_assoc] at hh
    apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun y _ => hh y))
      (sq_nonneg _)).trans
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (decay_shifted_grid (by linarith) hn _) hC.le
  intro t ht' J hJ
  obtain ⟨N,hN⟩ := ((mesh_tendsto.const_mul J).eventually
    (gt_mem_nhds (by simp : J * 0 < (1:ℝ)))).exists
  have hi (y : Grid N) : Integrable (fun v => ‖smoothKernel (damp P g t) J (v-gridPoint y)‖) haarTorus :=
    (((h.damped_box t).kernel_cont hJ).comp (continuous_id.sub continuous_const)).norm
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht := integral_mono ((integrable_finset_sum _ (fun i _ => hi i)).const_mul (mesh N ^ 2))
    (integrable_const (C*264)) (hb t ht' J hJ N (le_of_lt hN))
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => hi i)] at ht
  simp only [integral_sub_right_eq_self (fun v => ‖smoothKernel (damp P g t) J v‖), sum_const, card_univ,
    nsmul_eq_mul, mesh_card, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (mesh_pos N).ne'),
    one_mul,integral_const,probReal_univ,one_smul] at ht
  exact ht


theorem block_norm (H : Cutoff ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ J : ℝ, 1 ≤ J → ∀ j u,
      ‖block ρ j (cutSpectrum (damp P g t) J u)‖ ≤ C * ‖block ρ j u‖ := by
  obtain ⟨C,hC,hk⟩ := h.kernel_L1
  refine ⟨C,hC,fun t ht J hJ j u => ?_⟩
  rw [block_mult (h.damped_box t) H hJ]
  exact ((h.damped_box t).lowPass_norm hJ _).trans
    (mul_le_mul_of_nonneg_right (hk t ht J hJ) (norm_nonneg _))

end GapSymbol
end Kawasaki.Comparison

