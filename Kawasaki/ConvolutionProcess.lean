import Kawasaki.ConvolutionGaussian
import Kawasaki.GaussianRecurrence

/-! The stationary convolution at real times. Each coordinate is a Wiener integral over the full past. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}

def process (ξ : Isonormal P SpaceTime) (a d : ℝ) (hν : 0 < ν)
    (t : ℝ) (w : Ω) (i : RealMode) := ξ.action (kernel a d hν t i) w

theorem marginal (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) (t : ℝ) :
    MeasurePreserving (process ξ a d hν t) P (Quadratic.product (weight (wickScale a d ν))) := by
  refine images (x := kernel a d hν t) ξ
    (fun i => (RealMode.weight_pos (by unfold wickScale; positivity) i).le) ?_
  intro i j
  rw [kernel_inner ha hd hν le_rfl]
  simp

theorem spectrum_law (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) (M t : ℝ) :
    MeasurePreserving (assemble M ∘ process ξ a d hν t) P (Wick.reference M (wickScale a d ν)) :=
  (MeasurePreserving.mk (OU.assemble_meas M) rfl).comp (marginal ξ ha hd hν t)

omit [IsProbabilityMeasure P] in
theorem covariance (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) (hst : s ≤ t) (i j : RealMode) :
    (∫ w, process ξ a d hν s w i * process ξ a d hν t w j ∂P) =
      if i = j then weight (wickScale a d ν) i * exp (-(OU.damping ν 0 i * (t-s))) else 0 :=
  (ξ.covariance _ _).trans (kernel_inner ha hd hν hst i j)

theorem moment (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) (hst : s ≤ t) (i : RealMode) (p : ℕ) :
    (∫ w, ‖process ξ a d hν t w i - process ξ a d hν s w i‖^(2*p) ∂P) ≤
      (2*(p:ℝ)*(1/(a*d^2)*rate i))^p * (t-s)^p := by
  let x := kernel a d hν t i
  let y := kernel a d hν s i
  have hl : MeasurePreserving (ξ.action (x-y)) P (Quadratic.law (‖x-y‖^2)) :=
    ⟨(Lp.stronglyMeasurable _).measurable,ξ.gaussian _⟩
  refine le_trans (le_of_eq ?_) ((Chaos.gauss_moment hl (sq_nonneg _) p).trans ?_)
  · apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (ξ.action x) (ξ.action y)] with w hw
    rw [map_sub,hw,Pi.sub_apply,Real.norm_eq_abs,(even_two_mul p).pow_abs]
    rfl
  · rw [← mul_pow,mul_assoc (2*(p:ℝ))]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (kernel_incr ha hd hν hst i) (by positivity)) _

end Kawasaki.Convolution

