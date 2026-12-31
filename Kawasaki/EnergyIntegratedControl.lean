import Kawasaki.EnergyItoIsometry

/-! Predictable shifts are actual continuous paths of the time integrals of the retained coordinates. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {T σ R K L t s a u : ℝ} {p q : Phase} {i : RealMode}
    {l h m : Window T} {w v : Noise T} {Q : Measure (Noise T)}
    {b b₁ b₂ : Noise T → ℝ → Phase} {S S₁ S₂ : Noise T → ℝ}
    {U U₁ U₂ : Noise T → Noise T} {j n k : ℕ}

variable {ht : 0 ≤ T} {B : Noise T → ℝ → Phase}
    {f : ℕ → Noise T → ℝ → Phase} {V : ℕ → Noise T → ℝ} {Y : ℕ → Noise T → Noise T}


def integratedSignal (ht : 0 ≤ T) (β : ℝ → Phase) : Noise T :=
  collectNoise ht (fun i s => ∫ t, amplitudes (β t) i ∂timeLaw s)

theorem integral_signal_cont (ht : 0 ≤ T) {β : ℝ → Phase} (hb : MemLp β 2 (timeLaw T))
    (i : RealMode) : Continuous (fun s : Window T => ∫ t, amplitudes (β t) i ∂timeLaw s) := by
  obtain ⟨F,ha,he⟩ := (Changes.primitive (signal_int hb i)).lift ht
  have hc : ContinuousOn F (Icc 0 T) := by
    simpa only [uIcc_of_le ht] using ha.ac.continuousOn
  exact (continuousOn_iff_continuous_restrict.mp hc).congr fun s => (he s s.property).symm

theorem integratedSignal_eval (ht : 0 ≤ T) {β : ℝ → Phase} (hb : MemLp β 2 (timeLaw T))
    (i : RealMode) (s : Window T) :
    integratedSignal ht β i s = ∫ t, amplitudes (β t) i ∂timeLaw s :=
  collectNoise_eval ht (integral_signal_cont ht hb) i s

theorem integratedSignal_adds (ht : 0 ≤ T) {β : ℝ → Phase} (hb : MemLp β 2 (timeLaw T))
    (w : Noise T) : Adds w (w + integratedSignal ht β) β := by
  intro i s
  rw [Pi.add_apply,ContinuousMap.add_apply,add_sub_cancel_left,integratedSignal_eval ht hb]
  rfl

theorem integratedSignal_meas (ht : 0 ≤ T) (hb : Measurable (Function.uncurry b)) :
    Measurable (fun w => integratedSignal ht (b w)) := by
  refine (collectNoise_meas ht).comp (measurable_pi_lambda _ fun i =>
    measurable_pi_lambda _ fun s => ?_)
  exact (measurable_const.mul ((phase_eval i).measurable.comp hb)).stronglyMeasurable.integral_prod_right'
    (ν := timeLaw s) |>.measurable

theorem integratedSignal_path (ht : 0 ≤ T) (X : Trajectory T) :
    integratedSignal ht (unfoldPath ht X) = controlPath ht X := by
  have hx : MemLp (unfoldPath ht X) 2 (timeLaw T) :=
    MemLp.of_bound (unfold_cont ht X).aestronglyMeasurable ‖X‖
      (ae_of_all _ fun _ => X.norm_coe_le_norm _)
  exact (integratedSignal_adds ht hx 0).unique (controlPath_adds ht X 0)

end Kawasaki.Energy

