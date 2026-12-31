import Kawasaki.ReverseError

/-! Evaluate the linear term of a finite-dimensional cylinder test
using the compensated product against the bounded initial derivative. -/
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

def linearTest (u : E → ι → ℝ) (f : (ι → ℝ) → ℝ) (N : ι → ℝ → W → ℝ)
    (M : ℝ → W → ℝ) (Y : ℝ → W → E) (t : ℝ) (w : W) :=
  f (u (Y 0 w)) * M t w + ∑ i, partialAt f i (u (Y 0 w)) * (N i t w * M t w)

def derivativeTest (μ : Measure E) (u : E → ι → ℝ) (f : (ι → ℝ) → ℝ) (r : ι → ℝ) :=
  ∑ i, (∫ z, partialAt f i (u z) ∂μ) * r i

variable (h : Coordinate P 𝓕 Y x b M c)
    (hu : ∀ i, Coordinate P 𝓕 Y (fun z => u z i) (B i) (N i) (v i))
    (hr : ∀ i, LinearBracket P 𝓕 1 (N i) M (r i)) (hf : Test f K)

include hu

omit [BorelSpace E] [IsProbabilityMeasure P] [Fintype ι] in
theorem obs_cont : Continuous u := continuous_pi fun i => (hu i).obs

include h hr hf in
theorem linear_integral (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (linearTest u f N M Y t) P ∧
      (∫ w, linearTest u f N M Y t w ∂P) = t * derivativeTest (P.map (Y 0)) u f r := by
  have hc := obs_cont hu
  have hg := hf.diff.continuous.comp hc
  have hF : Integrable (fun w => f (u (Y 0 w))*M t w) P :=
    (h.bracket.left.mart.integrable ht).bdd_mul
      (hg.measurable.comp (h.motion.rev.meas _ le_rfl)).aestronglyMeasurable
        (ae_of_all _ fun _ => hf.bound _)
  have hm (i) := ((hf.partial_cont i).comp hc).measurable
  let G (i : ι) (w : W) := partialAt f i (u (Y 0 w)) * (N i t w * M t w)
  have hi (i) : Integrable (G i) P :=
    (((hr i).left.lp ht).integrable_mul ((hr i).right.lp ht)).bdd_mul
      ((hm i).comp (h.motion.rev.meas _ le_rfl)).aestronglyMeasurable
        (ae_of_all _ fun _ => hf.partial_bound i _)
  have hS : Integrable (fun w => ∑ i, G i w) P := integrable_finset_sum _ fun i _ => hi i
  refine ⟨hF.add hS,?_⟩
  unfold linearTest
  rw [integral_add hF hS,h.centered (F := fun x => f (u x)) ht hg.measurable (fun _ => hf.bound _),zero_add,
    integral_finset_sum _ (fun i _ => hi i),derivativeTest,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he := (hr i).weighted le_rfl ht.1 ht.2 ((hm i).comp h.past)
    (fun _ => hf.partial_bound i _)
  simp only [inc,(hr i).left.zero,(hr i).right.zero,Pi.zero_apply,sub_zero,
    Function.comp_apply] at he
  have he' := h.motion.expectation (hm i) le_rfl
  simp only [Function.comp_apply] at he'
  dsimp only [G]
  rw [he,he']; ring

include hf in
omit [BorelSpace E] [IsProbabilityMeasure P] in
theorem linear_error (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᵐ w ∂P, |f (u (Y t w))*M t w - linearTest u f N M Y t w| ≤
      K * ∑ i, item Y (B i) (N i) M t w := by
  filter_upwards [ae_all_iff.mpr (fun i => (hu i).step ht)] with w hw
  have he := hf.remainder (u (Y 0 w)) (u (Y t w)) (fun i => N i t w)
    (fun i => average Y (B i) t w) ht.1 hw
  have hz := mul_le_mul_of_nonneg_right he (abs_nonneg (M t w))
  rw [← abs_mul,sub_mul,sub_mul,Finset.sum_mul,mul_assoc,Finset.sum_mul] at hz
  simp only [linearTest,item,sub_add_eq_sub_sub,mul_assoc] at hz ⊢
  exact hz

end Kawasaki.Reversal
