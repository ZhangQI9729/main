import Kawasaki.ReversalFinite

/-! Remark after th:identify. Integration by parts in an arbitrary smooth mean-zero real direction. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M s K : ℝ} {z : Spectrum}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}
variable {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℝ} (h : StationarySolution P Y M a d ν A χ U V)
local notation "μY" => P.map (Y.field zero_lt_one 0)
local notation "X₀" => coordinates H (-1)

include h

theorem smooth_ibp (ha : 0 < a) (hd : 0 < d) (hc : χ ≠ 0)
    (j : ι → RealMode) (hf : Test f K) (φ : TorusDist.Test)
    (hr : ∀ x, conj (φ.val x) = φ.val x) (hm : fourierT φ.val 0 = 0) :
    (∫ x, fderiv ℝ f (X₀ x ∘ j) (read (fourierT φ.val) ∘ j) ∂μY) =
      ∫ x, direction V a d ν A χ φ x * f (X₀ x ∘ j) ∂μY := by
  haveI := Measure.isProbabilityMeasure_map (μ := P) (Y.measurable zero_lt_one 0).aemeasurable
  let G x := f (X₀ x ∘ j)
  let B x := scoreSize V a d ν A χ x * testPrice φ
  have hb : AllLp μY B := (scoreSize_lp h hc).mul (AllLp.const _)
  have hi := (hb.mul (test_lp hf j)).integrable.norm
  have hl : Tendsto (fun J => ∫ x, partialScore V a d ν A χ φ J x * G x ∂μY) atTop
      (𝓝 (∫ x, direction V a d ν A χ φ x * G x ∂μY)) := by
    refine tendsto_integral_of_dominated_convergence _ ?_ hi ?_ ?_
    · intro J
      exact (partialScore_meas (h.powers hc).2.1.meas a d ν A χ φ J).aestronglyMeasurable.mul
        (test_lp (P := P) (Y := Y) hf j).integrable.aestronglyMeasurable
    · intro J
      refine ae_of_all _ fun x => ?_
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((partialScore_bound V a d ν A χ φ x J).trans (le_abs_self _)) (norm_nonneg _)
    exact ae_of_all _ fun x => (partialScore_limit V a d ν A χ φ x).mul_const _
  refine tendsto_nhds_unique tendsto_const_nhds (hl.congr' ?_)
  filter_upwards [cut_cofinal.eventually (eventually_ge_atTop (Finset.univ.image j))] with J hJ
  rw [finite_direction h ha hd j hf _ (S := cut J)
    (fun i => hJ (Finset.mem_image_of_mem j (Finset.mem_univ i)))]
  apply integral_congr_ae
  filter_upwards [partial_score_ae h hc hr hm] with x hx
  rw [hx J]

end Kawasaki.Reversal

