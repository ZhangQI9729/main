import Kawasaki.ConvolutionStationary

/-! The normalized temporal white noises coupled to each real Fourier mode. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {f g : ℝ → ℝ} {u v : ℝ}

def channel (a d : ℝ) (i : RealMode) (hf : MemLp f 2 volume) :=
  (OU.amplitude a d i)⁻¹ • source a d i hf

theorem channel_inner (ha : 0 < a) (hd : 0 < d) (i j : RealMode)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℝ (channel a d i hf) (channel a d j hg) =
      if i = j then ∫ x, f x * g x else 0 := by
  rw [channel,channel,real_inner_smul_left,real_inner_smul_right,source_inner ha hd]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,if_pos rfl,← OU.amplitude_sq ha hd]
    have h := OU.amplitude_pos ha hd i
    field_simp
  simp [h]

theorem channel_sub (a d : ℝ) (i : RealMode)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    channel a d i hf-channel a d i hg = channel a d i (hf.sub hg) := by
  rw [channel,channel,channel,← smul_sub]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (source a d i hf) (source a d i hg),
    (driver_lp a d i hf).coeFn_toLp,(driver_lp a d i hg).coeFn_toLp,
    (driver_lp a d i (hf.sub hg)).coeFn_toLp] with z hz h1 h2 h3
  rw [hz,Pi.sub_apply,source,source,source,h1,h2,h3,driver,driver,driver,Pi.sub_apply,sub_mul]

theorem channel_norm (ha : 0 < a) (hd : 0 < d) (i : RealMode) (hf : MemLp f 2 volume) :
    ‖channel a d i hf‖^2 = ∫ x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,channel_inner ha hd,if_pos rfl]
  simp only [sq]

theorem channel_kernel (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (t : ℝ) (i : RealMode) :
    kernel a d hν t i = OU.amplitude a d i • channel a d i (decay_lp (positive hν i) t) := by
  rw [channel,smul_inv_smul₀ (OU.amplitude_pos ha hd i).ne']
  rfl

end Kawasaki.Convolution

