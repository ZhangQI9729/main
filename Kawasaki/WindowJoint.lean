import Kawasaki.WindowLaw

/-! The joint law of the continuous field and its Brownian coordinates.
The time index of each noise coordinate ranges over the whole interval. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Comparison
open RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ D T M a d : ℝ} {φ : ℕ → ℕ}
    {z : ℕ → Window T} {x y u v u' v' : ℝ → Rough H}
    {W W' : Type} [m : MeasurableSpace W] [m' : MeasurableSpace W']
    {P : Measure W} {R : Measure W'} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {𝓕 : Filtration ℝ m} {𝓖 : Filtration ℝ m'} {Y : FieldVersions H W} {Y' : FieldVersions H W'}
    {G L : W × ℝ → Rough H} {G' L' : W' × ℝ → Rough H}

def whitePaths (T a d : ℝ) (B : RealMode → ℝ → W → ℝ) (w : W)
    (i : RealMode) (t : Window T) := (OU.amplitude a d i)⁻¹ * B i t w

variable {B : RealMode → ℝ → W → ℝ}
omit [IsProbabilityMeasure P] in
theorem white_bracket (hb : DiagonalBracket P 𝓕 T B (fun i : RealMode => 1/(a*d^2)*rate i))
    (ha : 0 < a) (hd : 0 < d) :
    DiagonalBracket P 𝓕 T (fun i t w => (OU.amplitude a d i)⁻¹ * B i t w) (fun _ => 1) := by
  constructor
  · intro i
    have hp := OU.amplitude_pos ha hd i
    have he : (OU.amplitude a d i)⁻¹ * ((OU.amplitude a d i)⁻¹ * (1/(a*d^2)*rate i)) = 1 := by
      rw [← OU.amplitude_sq ha hd]
      field_simp
    simpa only [he] using (hb.diag i).rescale (OU.amplitude a d i)⁻¹ (OU.amplitude a d i)⁻¹
  · intro i j hi
    simpa only [mul_zero] using
      (hb.off i j hi).rescale (OU.amplitude a d i)⁻¹ (OU.amplitude a d j)⁻¹

namespace WindowSolution
variable {B : RealMode → ℝ → W → ℝ} {B' : RealMode → ℝ → W' → ℝ}
    (h : WindowSolution P 𝓕 Y M a d ν A χ T G L)
    (h' : WindowSolution R 𝓖 Y' M a d ν A χ T G' L')
    (ht : 0 ≤ T)

include h h' ht

theorem joint_law (hν : 0 < ν) (h0 : P.map Y.initial = R.map Y'.initial)
    (hn : DrivenBy P Y L ν A χ T B) (hn' : DrivenBy R Y' L' ν A χ T B') :
    P.map (fun w => (Y.path rough_pos T w,whitePaths T a d B w)) =
    R.map (fun w => (Y'.path rough_pos T w,whitePaths T a d B' w)) := by
  letI : MeasurableSpace (Paths H T) := borel _
  letI : BorelSpace (Paths H T) := ⟨rfl⟩
  obtain ⟨ψ,hψ,h₁,h₂⟩ := h.common h'
  let F (x : Paths H T) := (DPath.ofContinuous x,fun i t =>
    (OU.amplitude a d i)⁻¹ * readWindow ht H (wickScale a d ν) ν A χ ψ x i t)
  have hm : Measurable F := DPath.continuous_ofContinuous.measurable.prodMk
    (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun t =>
      measurable_const.mul ((measurable_pi_apply t).comp ((measurable_pi_apply i).comp
        (readWindow_meas (H := H) ht (wickScale a d ν) ν A χ ψ))))
  have he := congrArg (Measure.map F) (h.same_trace h' ht hν h0)
  rw [Measure.map_map hm (sample_meas ht Y),Measure.map_map hm (sample_meas ht Y')] at he
  refine Eq.trans (Measure.map_congr ?_) (he.trans (Measure.map_congr ?_))
  · filter_upwards [reads ht h₁,hn] with w hw hw'
    exact Prod.ext rfl (funext fun i => funext fun t => congrArg ((OU.amplitude a d i)⁻¹ * ·)
      ((hw' _ _ t.property).trans (hw i t).symm))
  filter_upwards [reads ht h₂,hn'] with w hw hw'
  exact Prod.ext rfl (funext fun i => funext fun t => congrArg ((OU.amplitude a d i)⁻¹ * ·)
    ((hw i t).trans (hw' _ _ t.property).symm))

end WindowSolution
end Kawasaki.Comparison
