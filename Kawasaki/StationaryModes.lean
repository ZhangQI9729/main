import Kawasaki.StableResponse
import Kawasaki.StationaryGaussian

/-! The stationary marginal in all real nonconstant modes, including
independence across modes. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}
variable {a d ν A χ m₀ : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}
variable {T t s : ℝ}
namespace OU
open ProbeMartingales

def modeVector (Y : FieldVersions H W) (t : ℝ) (w : W) (i : RealMode) := modePath Y i w t

theorem modeVector_meas (Y : FieldVersions H W) (t : ℝ) : Measurable (modeVector Y t) :=
  measurable_pi_lambda _ fun i =>
    ((RealMode.probe i).view_cont _ _).measurable.comp (Y.measurable _ _)

omit [IsProbabilityMeasure P] in
theorem modeVector_stationary (h : StationarySolution P Y m₀ a d ν A 0 U V) (t : ℝ) :
    P.map (modeVector Y t) = P.map (modeVector Y 0) := by
  let f (x : Little H (-1)) (i : RealMode) := (RealMode.probe i).view H (-1) x
  have hf : Measurable f := measurable_pi_lambda _ fun i => ((RealMode.probe i).view_cont _ _).measurable
  have hc := h.reversible 1 zero_lt_one
  have he : P.map (Y.state zero_lt_one t) = P.map (Y.state zero_lt_one 0) :=
    (FieldVersions.marginal hc t).trans (FieldVersions.marginal hc 0).symm
  have hr := congrArg (Measure.map f) he
  rw [Measure.map_map hf (show Measurable (Y.state zero_lt_one t) from Y.measurable _ _),
    Measure.map_map hf (show Measurable (Y.state zero_lt_one 0) from Y.measurable _ _)] at hr
  exact hr

theorem stationary_modes (h : StationarySolution P Y m₀ a d ν A 0 U V)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hA : A < 4*Real.pi^2*ν) (S : Finset RealMode) :
    P.map (fun w (i : S) => modeVector Y 0 w i.val) =
      normalProduct (fun i : S => equilibriumVar a d ν A i.val) := by
  obtain ⟨N,hN,he⟩ := h.toFieldSolution.martingales
  let X (n : ℕ) (w : W) (i : S) := modeVector Y n w i.val
  let Z (n : ℕ) (w : W) (i : S) := responseAt N a d ν A n i.val w
  have hx (n) : Measurable (X n) := S.measurable_restrict.comp (modeVector_meas Y n)
  have hm (n : ℕ) (i : S) := responseAt_meas ha hd hN ν A n i.val
  have hz (n) : Measurable (Z n) := measurable_pi_lambda _ (hm n)
  have hs (n) : P.map (X n) = P.map (X 0) := by
    have ht : P.map (modeVector Y n) = P.map (modeVector Y ((0:ℕ):ℝ)) := by
      rw [Nat.cast_zero,modeVector_stationary h]
    have eq := congrArg (Measure.map S.restrict) ht
    rw [Measure.map_map S.measurable_restrict (modeVector_meas _ _),
      Measure.map_map S.measurable_restrict (modeVector_meas _ _)] at eq
    exact eq
  have hl (n) : P.map (Z n) = normalProduct (fun i : S => incrementVar a d ν A n i.val) := by
    have hi := iIndepFun_iff_finset.mp (responseAt_independent ha hd hN ν A n) S
    have hu := (iIndepFun_iff_map_fun_eq_pi_map
      (f := fun i : S => responseAt N a d ν A n i.val) fun i => (hm n i).aemeasurable).mp hi
    simp_rw [responseAt_law ha hd hN he (Nat.cast_nonneg n)] at hu
    exact hu
  have he' : ∀ᵐ w ∂P, Tendsto (fun n => X n w - Z n w) atTop (𝓝 0) := by
    filter_upwards [responseAt_eq ha hd he] with w hw
    apply tendsto_pi_nhds.mpr
    intro i
    have hu := ((decay (damping_pos hν hA i.val)).comp tendsto_natCast_atTop_atTop).mul_const
      (modePath Y i.val w 0)
    simpa only [X,Z,modeVector,Pi.sub_apply,hw _ _ (Nat.cast_nonneg _),sub_sub_cancel,
      Function.comp_apply,zero_mul,Pi.zero_apply] using hu
  have hg := stationary_normal hx hz hs hl
    (fun n i => incrementVar_nonneg ha hd (Nat.cast_nonneg n) ν A i.val)
    (fun i : S => (equilibriumVar_pos ha hd hν hA i.val).le)
    (fun i => (incrementVar_limit hν hA a d i.val).comp tendsto_natCast_atTop_atTop) he'
  simpa only [X,Nat.cast_zero] using hg

end OU
end Kawasaki
