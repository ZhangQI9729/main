import Kawasaki.ReversalScoreModes

/-! Sum the coordinate identities on any finite set containing the active coordinates of a cylinder. -/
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

theorem cylinder_derivative (j : ι → RealMode) {S : Finset RealMode} (hS : ∀ i, j i ∈ S)
    (u v : Modes) (f : (ι → ℝ) → ℝ) :
    fderiv ℝ f (u ∘ j) (v ∘ j) = ∑ i ∈ S, derivative j i f u * v i := by
  simp only [coordinate_sum,derivative,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp [hS l]

theorem test_lp (hf : Test f K) (j : ι → RealMode) :
    AllLp μY (fun x => f (X₀ x ∘ j)) := by
  haveI := Measure.isProbabilityMeasure_map (μ := P) (Y.measurable zero_lt_one 0).aemeasurable
  have hm := hf.diff.continuous.comp (show Continuous (fun x => X₀ x ∘ j) from
    continuous_pi fun l => (continuous_apply (j l)).comp (coordinates_cont H (-1)))
  exact (AllLp.const (μ := μY) (1:ℝ)).mono hm.aestronglyMeasurable (C := K)
    (fun x => by simp only [norm_one,mul_one]; exact hf.bound _)

theorem derivative_lp (hf : Test f K) (j : ι → RealMode) (i : RealMode) :
    AllLp μY (fun x => derivative j i f (X₀ x)) := by
  haveI := Measure.isProbabilityMeasure_map (μ := P) (Y.measurable zero_lt_one 0).aemeasurable
  apply AllLp.finset
  intro l _
  by_cases he : j l = i
  · simp only [if_pos he]
    have hm := (hf.partial_cont l).comp (show Continuous (fun x => X₀ x ∘ j) from
      continuous_pi fun r => (continuous_apply (j r)).comp (coordinates_cont H (-1)))
    exact (AllLp.const (μ := μY) (1:ℝ)).mono hm.aestronglyMeasurable (C := K)
      (fun x => by simp only [norm_one,mul_one]; exact hf.partial_bound _ _)
  simp only [if_neg he]
  exact AllLp.const _

include h in
theorem finite_direction (ha : 0 < a) (hd : 0 < d)
    (j : ι → RealMode) (hf : Test f K) (v : Modes)
    {S : Finset RealMode} (hS : ∀ i, j i ∈ S) :
    (∫ x, fderiv ℝ f (X₀ x ∘ j) (v ∘ j) ∂μY) =
      ∫ x, (∑ i ∈ S, score V a d ν A χ i x * v i) * f (X₀ x ∘ j) ∂μY := by
  haveI := Measure.isProbabilityMeasure_map (μ := P) (Y.measurable zero_lt_one 0).aemeasurable
  have he (i : RealMode) (x : Little H (-1)) :
      score V a d ν A χ i x * v i * f (X₀ x ∘ j) =
        score V a d ν A χ i x * f (X₀ x ∘ j) * v i := mul_right_comm _ _ _
  simp only [cylinder_derivative j hS,Finset.sum_mul,he]
  rw [integral_finset_sum _ (fun i _ => ((derivative_lp hf j i).integrable.mul_const (v i))),
    integral_finset_sum _ (fun i _ => (((score_lp h i).mul (test_lp hf j)).integrable.mul_const (v i)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_mul_const,integral_mul_const,reversal_ibp h ha hd j i hf]

end Kawasaki.Reversal

