import Kawasaki.ReverseModes

/-! §7, e:ibpmarg. The cylinder may omit the direction in which the
identity is tested. It is also allowed to list coordinates repeatedly. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M D s K : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

variable {ι : Type} [Fintype ι]

def derivative (j : ι → RealMode) (i : RealMode) (f : (ι → ℝ) → ℝ) (x : Modes) :=
  ∑ l, if j l = i then partialAt f l (x ∘ j) else 0

theorem derivative_integral {E : Type} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {u : E → Modes} (hu : Measurable u) (j : ι → RealMode) (i : RealMode)
    {f : (ι → ℝ) → ℝ} (hf : Test f K) (a d : ℝ) :
    derivativeTest μ (fun z => u z ∘ j) f (fun l => (probe (j l)).energy (probe i) a d) =
      1/(a*d^2)*rate i * ∫ z, derivative j i f (u z) ∂μ := by
  have hm : Measurable (fun z => u z ∘ j) := measurable_pi_lambda _
    fun l => (measurable_pi_apply _).comp hu
  have hi (l : ι) : Integrable (fun z => if j l = i then partialAt f l (u z ∘ j) else 0) μ := by
    by_cases he : j l = i
    · simp only [if_pos he]
      exact Integrable.of_bound ((hf.partial_cont l).measurable.comp hm).aestronglyMeasurable _
        (ae_of_all _ fun z => hf.partial_bound l _)
    simp [he]
  unfold derivativeTest derivative
  rw [integral_finset_sum _ (fun l _ => hi l),Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases he : j l = i
  · simp only [RealMode.energy,he,ite_true]; ring
  simp [RealMode.energy,he]

theorem reversal_ibp (h : StationarySolution P Y M a d ν A χ U V)
    (ha : 0 < a) (hd : 0 < d) (j : ι → RealMode) (i : RealMode) {f : (ι → ℝ) → ℝ}
    (hf : Test f K) :
    (∫ z, derivative j i f (coordinates H (-1) z) ∂P.map (Y.field zero_lt_one 0)) =
      ∫ z, score V a d ν A χ i z * f (coordinates H (-1) z ∘ j)
        ∂P.map (Y.field zero_lt_one 0) := by
  obtain ⟨N,hN,he⟩ := h.toFieldSolution.martingales
  have hu := coordinate h hN he
  have hi := cylinder_ibp (u := fun z => coordinates H (-1) z ∘ j) (hu i)
    (fun l => hu (j l)) (fun l => hN.bracket 1 zero_le_one (probe (j l)) (probe i)) hf
  haveI := Measure.isProbabilityMeasure_map (Y.measurable zero_lt_one 0).aemeasurable (μ := P)
  rw [Y.state_eq _ le_rfl,derivative_integral (coordinates_cont _ _).measurable j i hf] at hi
  apply mul_left_cancel₀ (show 1/(a*d^2)*rate i ≠ 0 from
    (mul_pos (by positivity) (rate_pos i)).ne')
  rw [hi,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [Function.comp_def]
    linear_combination f (fun l => coordinates H (-1) z (j l)) * score_eq V ha hd ν A χ i z

end Kawasaki.Reversal
