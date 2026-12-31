import Kawasaki.ReverseLinear

/-! §7, p:reversal-ibp, arbitrary continuous state space and arbitrary
finite family of test coordinates, with possibly non-diagonal brackets. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
variable {W E ι : Type} [m : MeasurableSpace W] [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] {P : Measure W} [IsProbabilityMeasure P]
    {Y : ℝ → W → E} {b F x : E → ℝ} {t K : ℝ}
variable {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {c d : ℝ}
open Finset
open Coordinate
variable [Fintype ι] {u : E → ι → ℝ} {B : ι → E → ℝ} {N : ι → ℝ → W → ℝ}
    {v r : ι → ℝ} {f : (ι → ℝ) → ℝ}

variable (h : Coordinate P 𝓕 Y x b M c)
    (hu : ∀ i, Coordinate P 𝓕 Y (fun z => u z i) (B i) (N i) (v i))
    (hr : ∀ i, LinearBracket P 𝓕 1 (N i) M (r i)) (hf : Test f K)

include h hu hr hf

theorem first_order (ht : t ∈ Icc (0:ℝ) 1) :
    |(∫ w, f (u (Y t w))*M t w ∂P) - t * derivativeTest (P.map (Y 0)) u f r| ≤
      t * (K * ∑ i, cost (P.map (Y 0)) (B i) (v i)) * √(t*c) := by
  obtain ⟨hl,he⟩ := linear_integral h hu hr hf ht
  have hi : Integrable (fun w => f (u (Y t w))*M t w) P :=
    (h.bracket.left.mart.integrable ht).bdd_mul
      ((hf.diff.continuous.comp (obs_cont hu)).measurable.comp
        (h.motion.rev.meas _ ht.1)).aestronglyMeasurable (ae_of_all _ fun _ => hf.bound _)
  have hj (i) := (hu i).item_bound h ht
  have hs : Integrable (fun w => ∑ i, item Y (B i) (N i) M t w) P :=
    integrable_finset_sum _ fun i _ => (hj i).1
  rw [← he,← integral_sub hi hl]
  have hd : Integrable (fun w => f (u (Y t w))*M t w-linearTest u f N M Y t w) P :=
    hi.sub hl
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono_ae hd.abs (hs.const_mul K) (linear_error hu hf ht)).trans
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => (hj i).1)]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun i (_ : i ∈ Finset.univ) => (hj i).2)
    hf.nonneg).trans
  rw [← Finset.sum_mul,← Finset.mul_sum]
  exact le_of_eq (by ring)

theorem cylinder_ibp :
    derivativeTest (P.map (Y 0)) u f r = -2 * ∫ z, f (u z) * b z ∂P.map (Y 0) := by
  have ht := h.endpoint_limit (F := fun z => f (u z))
    (hf.diff.continuous.comp (obs_cont hu)) (fun z => hf.bound _)
  let C := K * ∑ i, cost (P.map (Y 0)) (B i) (v i)
  have hz : Tendsto (fun t : ℝ => C * √(t*c)) (𝓝[>] 0) (𝓝 0) := by
    have he := (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_right nhdsWithin_le_nhds).mul_const c
    simpa using he.sqrt.const_mul C
  have he : Tendsto (fun t => (∫ w, f (u (Y t w))*M t w ∂P)/t -
      derivativeTest (P.map (Y 0)) u f r) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ hz
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht ht'
    have hp : 0 < t := ht
    rw [Real.norm_eq_abs,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
    apply (first_order h hu hr hf ⟨hp.le,le_of_lt ht'⟩).trans
    unfold C; exact le_of_eq (by ring)
  exact (sub_eq_zero.mp (tendsto_nhds_unique (ht.sub_const _) he)).symm

end Kawasaki.Reversal
