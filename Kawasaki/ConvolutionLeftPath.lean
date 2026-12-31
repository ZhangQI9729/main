import Kawasaki.ConvolutionTheorem
import Kawasaki.OUDriven

/-! The deterministic path limit of the left-endpoint integrals. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode JumpSystem
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν} {B : RealMode → ℝ → Ω → ℝ}
  {ρ : Plane → ℝ} {H : Cutoff ρ} {X : Ω → ℝ → RealMode → ℝ}
  {Z : Ω → C(Window T,Spectrum)}
open TopologicalSpace

omit [IsProbabilityMeasure P] in
theorem zero_of_mean_square {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hi : ∀ n, MemLp (f n) 2 P)
    (hl : Tendsto (fun n => ∫ w, (f n w)^2 ∂P) atTop (𝓝 0))
    (hg : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (g w))) : ∀ᵐ w ∂P, g w = 0 := by
  let F n w := f n w ^ 2
  have hu (n) : Integrable (F n) P := (hi n).integrable_sq
  have ht : TendstoInMeasure P F atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (fun n => (hu n).aestronglyMeasurable) aestronglyMeasurable_zero ?_
    have hh := ENNReal.tendsto_ofReal hl
    rw [ENNReal.ofReal_zero] at hh
    apply hh.congr
    intro n
    rw [sub_zero,eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm (hu n)]
    simp [F]
  obtain ⟨φ,hφ,h⟩ := ht.exists_seq_tendsto_ae
  filter_upwards [h] with w hw
  have he : g w ^ 2 = 0 := tendsto_nhds_unique (((hg w).pow 2).comp hφ.tendsto_atTop) hw
  exact sq_eq_zero_iff.mp he

def scaled (B : RealMode → ℝ → Ω → ℝ) (a d : ℝ) (i : RealMode) (t : ℝ) (w : Ω) :=
  OU.amplitude a d i * B i t w

omit [IsProbabilityMeasure P] in
theorem TwoSided.scaled_cont (hb : TwoSided P B) (a d : ℝ) (i : RealMode) (w : Ω) :
    Continuous (fun t => scaled B a d i t w) := continuous_const.mul (hb.continuous i w)

omit [IsProbabilityMeasure P] in
theorem TwoSided.scaled_zero (hb : TwoSided P B) (a d : ℝ) (i : RealMode) (w : Ω) :
    scaled B a d i 0 w = 0 := by simp [scaled,hb.zero]

omit [MeasurableSpace Ω] in
theorem left_scaled (B : RealMode → ℝ → Ω → ℝ) (a d ν : ℝ) (i : RealMode)
    (t : ℝ) (n : ℕ) (w : Ω) : left B a d ν i 0 t n w =
    OU.convolution (fun r => scaled B a d i r w) (OU.damping ν 0 i) t n := by
  simp only [left,meshSum,record,scaled,OU.convolution,timeSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

end Kawasaki.Convolution

