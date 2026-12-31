import Kawasaki.ConvolutionKernel
import Kawasaki.FreeEnergy

/-! The pushforward of orthogonal noise directions, including all real Fourier modes. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}

variable {ι : Type} {x : ι → SpaceTime} {v : ι → ℝ}
open Finset

omit [IsProbabilityMeasure P] in
theorem array_meas (ξ : Isonormal P SpaceTime) (x : ι → SpaceTime) :
    Measurable (fun w i => ξ.action (x i) w) :=
  measurable_pi_lambda _ fun _ => (Lp.stronglyMeasurable _).measurable

omit [IsProbabilityMeasure P] in
theorem finite [Fintype ι] [DecidableEq ι] (ξ : Isonormal P SpaceTime)
    (hv : ∀ i, 0 ≤ v i) (hx : ∀ i j, inner ℝ (x i) (x j) = if i = j then v i else 0)
    [IsFiniteMeasure P] :
    P.map (fun w i => ξ.action (x i) w) = normalProduct v := by
  apply Measure.ext_of_charFunDual
  funext L
  let c := dualCoeff L
  have he := ξ.normal (∑ i, c i • x i)
  have hn : ‖∑ i, c i • x i‖^2 = ∑ i, c i^2*v i := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,hx,mul_ite,
      mul_zero]
    simp [sq,mul_assoc]
  rw [dual_integral (array_meas ξ x),normalProduct_transform hv]
  rw [NormalWave,LinearIsometry.norm_map,hn,map_sum] at he
  simp only [map_smul] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [lp_sum_rep (fun i => ξ.action (x i)) (fun i w => ξ.action (x i) w)
    (fun _ => EventuallyEq.rfl) univ c] with w hw
  rw [hw]
  simp only [c,dualCoeff_apply]

theorem images [DecidableEq ι] (ξ : Isonormal P SpaceTime) (hv : ∀ i, 0 ≤ v i)
    (hx : ∀ i j, inner ℝ (x i) (x j) = if i = j then v i else 0) :
    MeasurePreserving (fun w i => ξ.action (x i) w) P (Quadratic.product v) := by
  refine ⟨array_meas ξ x,pi_law_ext ?_⟩
  intro S
  rw [Measure.map_map S.measurable_restrict (array_meas ξ x),Quadratic.product,
    Measure.infinitePi_map_restrict]
  refine finite (x := fun i : S => x i.val) ξ (fun i : S => hv i.val) ?_
  intro i j
  simp [hx]

end Kawasaki.Convolution

