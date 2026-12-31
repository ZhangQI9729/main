import Kawasaki.RadiusSymbol

/-! A pointwise bound on the difference of neighboring smooth kernels. -/
open MeasureTheory Filter Finset Real
open scoped Topology NNReal ComplexConjugate
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {J R s D : ℝ} {N : ℕ}
namespace Cutoff
variable (h : Cutoff ρ)
include h

theorem radius_peak :
    ∃ C : ℝ, 0 < C ∧ ∀ J R : ℝ, 1 ≤ J → J ≤ R → R ≤ J+1 → ∀ v,
      ‖smoothKernel ρ R v - smoothKernel ρ J v‖ ≤ C*J := by
  obtain ⟨A,ha,he⟩ := h.radius_symbol
  refine ⟨196*A,by positivity,fun J R hJ hr ht v => ?_⟩
  have hj : 0 < J := by linarith
  have hR := hj.trans_le hr
  have hb : ∑ k ∈ freqBox ⌈2*J⌉₊, (cutSymbol ρ J k:ℂ)*charT k v =
      ∑ k ∈ freqBox ⌈2*R⌉₊, (cutSymbol ρ J k:ℂ)*charT k v := by
    apply sum_subset (freqBox_mono (Nat.ceil_mono (by linarith)))
    intro k _ hk
    simp [not_ne_iff.mp (mt (h.cut_mem hj k) hk)]
  rw [h.kernel_eval hR,h.kernel_eval hj,trigSum_eval,trigSum_eval,hb,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _k ∈ freqBox ⌈2*R⌉₊, A/J) ?_ ?_)
  · apply sum_le_sum
    intro k _
    rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simpa using he J R hJ hr ht k
  rw [sum_const,nsmul_eq_mul]
  have hc : ((freqBox ⌈2*R⌉₊).card:ℝ) ≤ 49*R^2 := by
    simpa [enlargedBox,mul_comm,show (7:ℝ)^2=49 by norm_num] using card_enlargedBox (hJ.trans hr) 0
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ A/J)).trans ?_
  calc
    _ ≤ 49*(2*J)^2*(A/J) := by gcongr; linarith
    _ = _ := by field_simp; ring

end Cutoff

end Kawasaki

