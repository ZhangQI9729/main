import Kawasaki.ReversalDirection

/-! For smooth directions the projected logarithmic derivatives converge in every finite moment. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M s K : ℝ} {z : Spectrum}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

variable (h : StationarySolution P Y M a d ν A χ U V) (hc : χ ≠ 0)
local notation "μY" => P.map (Y.field zero_lt_one 0)

theorem partialScore_meas (hV : Measurable V) (a d ν A χ : ℝ) (φ : TorusDist.Test) (J : ℕ) :
    Measurable (partialScore V a d ν A χ φ J) := by
  unfold partialScore scoreSpectrum
  exact Finset.measurable_fun_sum _ fun k _ =>
    Complex.measurable_re.comp (((measurable_const.mul (coeff_cont _ _ _).measurable).add
      (measurable_const.mul ((coeff_cont _ _ _).measurable.comp hV))).mul measurable_const)

theorem direction_meas (hV : Measurable V) (a d ν A χ : ℝ) (φ : TorusDist.Test) :
    Measurable (direction V a d ν A χ φ) :=
  measurable_of_tendsto_metrizable (partialScore_meas hV a d ν A χ φ)
    (tendsto_pi_nhds.mpr (partialScore_limit V a d ν A χ φ))

include h hc

theorem scoreSize_lp : AllLp μY (scoreSize V a d ν A χ) := by
  haveI := Measure.isProbabilityMeasure_map (μ := P) (Y.measurable zero_lt_one 0).aemeasurable
  have hu : AllLp μY (fun x => ‖x‖) := fun p hp => (h.moments _ zero_lt_one p hp).norm
  have hv : AllLp μY (fun x => ‖V x‖) := fun p hp => ((h.powers hc).2.1.moments p hp).norm
  exact ((AllLp.const _).mul ((AllLp.const _).mul hu)).add
    ((AllLp.const _).mul ((AllLp.const _).mul hv))

theorem direction_lp (φ : TorusDist.Test) :
    AllLp μY (direction V a d ν A χ φ) ∧
    MomentLimit μY (partialScore V a d ν A χ φ) (direction V a d ν A χ φ) := by
  haveI := Measure.isProbabilityMeasure_map (μ := P) (Y.measurable zero_lt_one 0).aemeasurable
  let B x := scoreSize V a d ν A χ x * testPrice φ
  have hb : AllLp μY B := (scoreSize_lp h hc).mul (AllLp.const _)
  have hm := direction_meas (h.powers hc).2.1.meas a d ν A χ φ
  have hm' := partialScore_meas (h.powers hc).2.1.meas a d ν A χ φ
  have hg (x) : ‖direction V a d ν A χ φ x‖ ≤ ‖B x‖ :=
    (direction_bound V a d ν A χ φ x).trans (le_abs_self _)
  refine ⟨hb.mono hm.aestronglyMeasurable (C := 1) (fun x => by rw [one_mul]; exact hg x),?_⟩
  intro p hp
  have hp' := zero_lt_one.trans_le hp
  have hi := (hb.add hb).norm_rpow hp'.le
  conv_rhs => rw [← integral_zero (μ := μY) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _ ?_ hi ?_ ?_
  · intro n
    exact (((hm' n).sub hm).norm.pow_const p).aestronglyMeasurable
  · intro n
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      apply Real.rpow_le_rpow (norm_nonneg _) _ hp'.le
      have ht : ‖partialScore V a d ν A χ φ n x‖ ≤ ‖B x‖ := (partialScore_bound V a d ν A χ φ x n).trans (le_abs_self _)
      exact (norm_sub_le _ _).trans ((add_le_add ht (hg x)).trans_eq
        (by rw [← two_mul,← two_mul,norm_mul]; norm_num [B,abs_mul]))
  · refine ae_of_all _ fun x => ?_
    simpa only [sub_self,norm_zero,Real.zero_rpow hp'.ne'] using
      (((partialScore_limit V a d ν A χ φ x).sub_const (direction V a d ν A χ φ x)).norm.rpow_const (Or.inr hp'.le))


end Kawasaki.Reversal

