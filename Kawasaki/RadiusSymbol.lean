import Kawasaki.KernelL1

/-! Variation of a smooth radial symbol when the cutoff radius is increased by at most one. -/
open MeasureTheory Filter Finset Real
open scoped Topology NNReal ComplexConjugate
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {J R s D : ℝ} {N : ℕ}
namespace Cutoff
variable (h : Cutoff ρ)
include h

theorem radius_symbol :
    ∃ C : ℝ, 0 < C ∧ ∀ J R : ℝ, 1 ≤ J → J ≤ R → R ≤ J+1 → ∀ k,
      |cutSymbol ρ R k - cutSymbol ρ J k| ≤ C/J := by
  have hc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Plane) 2) fun x hx => by
      rw [Metric.mem_closedBall,dist_zero_right]; exact h.box _ hx
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc h.smooth (by simp)
  refine ⟨(C:ℝ)*2+1,by positivity,fun J R hJ hr ht k => ?_⟩
  have hj : 0 < J := by linarith
  have hR := hj.trans_le hr
  rcases le_total (2*R) (freqLen k) with hk|hk
  · rw [h.zero hR hk,h.zero hj (by linarith),sub_self,abs_zero]
    positivity
  let x := samplePoint R⁻¹ k
  have hx : ‖x‖ ≤ 2 := by
    have hs := (Real.sqrt_le_iff.mp hk).2
    have hh : x.1^2+x.2^2 ≤ 2^2 := by
      dsimp [x,samplePoint]
      field_simp
      linarith
    simpa using box_of_disk hh
  have he : samplePoint R⁻¹ k - samplePoint J⁻¹ k = ((J-R)/J) • x := by
    ext <;> simp only [x,samplePoint,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] <;> field_simp
  rw [← Real.norm_eq_abs,cutSymbol,cutSymbol]
  apply (hC.norm_sub_le _ _).trans
  rw [he,norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonpos (sub_nonpos.mpr hr),
    abs_of_pos hj]
  apply le_trans (b := (C:ℝ)*(1/J*2))
  · gcongr
    linarith
  · field_simp
    linarith

end Cutoff

end Kawasaki

