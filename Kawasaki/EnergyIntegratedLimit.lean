import Kawasaki.EnergyIntegratedControl

/-! Convergence in the path topology of all noise coordinates of the primitives. -/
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


theorem integratedSignal_difference (ht : 0 ≤ T) {x y : ℝ → Phase}
    (hx : MemLp x 2 (timeLaw T)) (hy : MemLp y 2 (timeLaw T)) (i : RealMode) :
    ‖integratedSignal ht x i - integratedSignal ht y i‖ ≤
      ∫ t, ‖amplitudes (x t) i - amplitudes (y t) i‖ ∂timeLaw T := by
  have hu : Integrable (fun t => amplitudes (x t) i) (timeLaw T) := signal_int hx i
  have hv : Integrable (fun t => amplitudes (y t) i) (timeLaw T) := signal_int hy i
  apply (ContinuousMap.norm_le _ (integral_nonneg (fun _ => norm_nonneg _))).mpr
  intro t
  rw [ContinuousMap.sub_apply,integratedSignal_eval ht hx,integratedSignal_eval ht hy,
    ← integral_sub (hu.mono_measure (time_le t.property.2)) (hv.mono_measure (time_le t.property.2))]
  exact (norm_integral_le_integral_norm _).trans
    (time_integral_le t.property.2 (hu.sub hv).norm (ae_of_all _ fun _ => norm_nonneg _))

theorem integratedSignal_limit (ht : 0 ≤ T) {x : ℕ → ℝ → Phase} {y : ℝ → Phase}
    (hx : ∀ n, MemLp (x n) 2 (timeLaw T)) (hb : ∀ n t, ‖x n t‖ ≤ R)
    (hy : MemLp y 2 (timeLaw T)) (he : ∀ t, ‖y t‖ ≤ R)
    (hl : ∀ᵐ t ∂timeLaw T, Tendsto (fun n => x n t) atTop (𝓝 (y t))) :
    Tendsto (fun n => integratedSignal ht (x n)) atTop (𝓝 (integratedSignal ht y)) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _)
    (fun n => integratedSignal_difference ht (hx n) hy i) ?_
  rw [← integral_zero (μ := timeLaw T) (G := ℝ)]
  apply tendsto_integral_of_dominated_convergence (fun _ => √(rate i)*(R+R))
  · exact fun n => ((signal_int (hx n) i).sub (signal_int hy i)).norm.aestronglyMeasurable
  · exact integrable_const _
  · refine fun n => ae_of_all _ fun t => ?_
    rw [norm_norm,← sub_amp,amplitudes,norm_mul,Real.norm_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((eval_le _ _).trans
      ((norm_sub_le _ _).trans (add_le_add (hb n t) (he t)))) (sqrt_nonneg _)
  filter_upwards [hl] with t h
  have hc : Continuous (fun p : Phase => amplitudes p i) := (continuous_apply i).comp amplitudes_cont
  simpa only [sub_self,norm_zero] using (((hc.tendsto _).comp h).sub_const (amplitudes (y t) i)).norm

end Kawasaki.Energy

