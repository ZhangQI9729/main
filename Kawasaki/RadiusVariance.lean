import Kawasaki.RadiusSymbol
import Kawasaki.RadiusProjection
import Kawasaki.CutoffLog

/-! Uniform inverse-radius estimate for the variation of the Wick counterterm. The low modes cancel exactly. -/
open MeasureTheory Filter Finset Real
open scoped Topology NNReal ComplexConjugate
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {J R s D : ℝ} {N : ℕ}
namespace Cutoff
variable (h : Cutoff ρ)
include h

open Chaos

theorem variance_step (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ J R : ℝ, 1 ≤ J → J ≤ R → R ≤ J+1 →
      |varianceAt ρ D false R - varianceAt ρ D false J| ≤ C/J := by
  obtain ⟨A,ha,he⟩ := h.radius_symbol
  have hv : 0 < scale D := by unfold scale; positivity
  refine ⟨392*A*scale D,by positivity,fun J R hJ hr ht => ?_⟩
  have hj : 0 < J := by linarith
  have hR := hj.trans_le hr
  have hn : ⌈2*J⌉₊ ≤ ⌈2*R⌉₊ := Nat.ceil_mono (by linarith)
  rw [varianceAt_box h D false hj hn,varianceAt,← sum_sub_distrib]
  let B := (A/J*2) * (scale D * (J^2)⁻¹)
  have hb : 0 ≤ B := by unfold B; positivity
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _k ∈ freqBox ⌈2*R⌉₊, B) ?_ ?_)
  · apply sum_le_sum
    intro k _
    simp only [radiusMask, Bool.false_eq_true,if_false]
    rcases le_total (freqLen k) J with hk|hk
    · rw [h.one hj hk,h.one hR (hk.trans hr),sub_self,abs_zero]
      exact hb
    have h₁ := h.cut_le_one R k
    have h₂ := h.cut_le_one J k
    have h₃ : 0 ≤ cutSymbol ρ R k := h.nonneg _
    have h₄ : 0 ≤ cutSymbol ρ J k := h.nonneg _
    have ht' : 0 ≤ freeVariance D k := by rw [free_eq]; positivity
    rw [← sub_mul,sq_sub_sq,abs_mul,abs_mul,abs_of_nonneg ht',
      abs_of_nonneg (add_nonneg h₃ h₄),mul_comm (cutSymbol ρ R k + _)]
    refine mul_le_mul (mul_le_mul (he J R hJ hr ht k) (by linarith : cutSymbol ρ R k +
      cutSymbol ρ J k ≤ 2) (by positivity) (by positivity)) ?_ ht' (by positivity)
    rw [free_eq]
    gcongr
  rw [sum_const,nsmul_eq_mul]
  have hc : ((freqBox ⌈2*R⌉₊).card:ℝ) ≤ 49*R^2 := by
    simpa [enlargedBox,mul_comm,show (7:ℝ)^2=49 by norm_num] using card_enlargedBox (hJ.trans hr) 0
  calc
    _ ≤ 49*(2*J)^2 * B := mul_le_mul_of_nonneg_right
      (hc.trans (by gcongr; linarith)) hb
    _ = _ := by unfold B; field_simp; ring

end Cutoff

end Kawasaki

