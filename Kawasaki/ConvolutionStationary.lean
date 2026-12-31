import Kawasaki.ConvolutionPast

/-! Joint Gaussian stationarity from the full two-time Gram kernel, with arbitrary repetitions of times and modes. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {Z : Ω → C(Window T,Spectrum)} {m p n : ℕ}
open scoped ComplexConjugate
variable {Y : ℝ → Ω → FourierL2} {u : ℝ} {k : Frequency}

variable {ι : Type} {x y : ι → SpaceTime}

omit [IsProbabilityMeasure P] in
theorem gaussian_transform [Fintype ι] [DecidableEq ι] (ξ : Isonormal P SpaceTime)
    (x : ι → SpaceTime) (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual (P.map (fun w i => ξ.action (x i) w)) L =
      Complex.exp (-((‖∑ i, dualCoeff L i • x i‖^2:ℝ):ℂ)/2) := by
  rw [dual_integral (array_meas ξ x)]
  have hh := ξ.normal (∑ i, dualCoeff L i • x i)
  rw [NormalWave,LinearIsometry.norm_map,map_sum] at hh
  simp only [map_smul] at hh
  refine Eq.trans ?_ hh
  apply integral_congr_ae
  filter_upwards [lp_sum_rep (fun i => ξ.action (x i)) (fun i w => ξ.action (x i) w)
    (fun _ => EventuallyEq.rfl) Finset.univ (dualCoeff L)] with w hw
  rw [hw,dualCoeff_apply]

theorem gram_law (ξ : Isonormal P SpaceTime)
    (h : ∀ i j, inner ℝ (x i) (x j) = inner ℝ (y i) (y j)) :
    P.map (fun w i => ξ.action (x i) w) = P.map (fun w i => ξ.action (y i) w) := by
  classical
  apply pi_law_ext
  intro S
  rw [Measure.map_map S.measurable_restrict (array_meas ξ x),
    Measure.map_map S.measurable_restrict (array_meas ξ y)]
  change P.map (fun w (i : S) => ξ.action (x i.val) w) =
    P.map (fun w (i : S) => ξ.action (y i.val) w)
  apply Measure.ext_of_charFunDual
  funext L
  rw [gaussian_transform ξ (fun i : S => x i.val),gaussian_transform ξ (fun i : S => y i.val)]
  simp only [← real_inner_self_eq_norm_sq,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,h]

theorem stationary (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) (u : ℝ) :
    P.map (fun w (t : ℝ) => process ξ a d hν t w) =
      P.map (fun w (t : ℝ) => process ξ a d hν (u+t) w) := by
  let x (z : ℝ × RealMode) := kernel a d hν z.1 z.2
  let y (z : ℝ × RealMode) := kernel a d hν (u+z.1) z.2
  have hh : ∀ i j, inner ℝ (x i) (x j) = inner ℝ (y i) (y j) := by
    rintro ⟨s,i⟩ ⟨t,j⟩
    simp only [x,y]
    rcases le_total s t with h|h
    · rw [kernel_inner ha hd hν h,kernel_inner ha hd hν (add_le_add_right h u),
        add_sub_add_left_eq_sub]
    rw [real_inner_comm,kernel_inner ha hd hν h,real_inner_comm,
      kernel_inner ha hd hν (add_le_add_right h u),add_sub_add_left_eq_sub]
  let f (v : ℝ × RealMode → ℝ) (t : ℝ) i := v (t,i)
  have hm : Measurable f :=
    measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have he := congrArg (Measure.map f) (gram_law ξ hh)
  rw [Measure.map_map hm (array_meas ξ x),Measure.map_map hm (array_meas ξ y)] at he
  exact he

end Kawasaki.Convolution

