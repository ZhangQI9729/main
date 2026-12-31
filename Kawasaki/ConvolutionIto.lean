import Kawasaki.ConvolutionInputs

/-! The transferred coordinates are actual mean-square limits of left-endpoint Brownian sums. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {f g : ℝ → ℝ} {u v : ℝ}
variable {B : RealMode → ℝ → Ω → ℝ} {ι : Type} [Fintype ι]
variable {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {B' : RealMode → ℝ → Ω' → ℝ} {n : ℕ}
open JumpSystem
open Finset hiding Ioc Icc Ioo Iic Ioi
variable {l m : ℕ}
variable {F : ℝ → Sample → RealMode → ℝ}
variable {X : Ω → ℝ → RealMode → ℝ}

def left (B : RealMode → ℝ → Ω → ℝ) (a d ν : ℝ) (i : RealMode) (u t : ℝ) (n : ℕ) (w : Ω) :=
  OU.amplitude a d i * meshSum (record B w) i u t (OU.kernel (OU.damping ν 0 i) t) n

def interval (X : Ω → ℝ → RealMode → ℝ) (ν : ℝ) (i : RealMode) (u t : ℝ) (w : Ω) :=
  X w t i - exp (-(OU.damping ν 0 i*(t-u))) * X w u i

def difference (F : ℝ → Sample → RealMode → ℝ) (a d ν : ℝ) (i : RealMode)
    (u t : ℝ) (n : ℕ) (z : Sample) :=
  OU.amplitude a d i * meshSum z i u t (OU.kernel (OU.damping ν 0 i) t) n -
    (F t z i - exp (-(OU.damping ν 0 i*(t-u))) * F u z i)

omit [IsProbabilityMeasure P] in
theorem Representation.diff_meas (h : Representation ξ a d hν B F) (i : RealMode)
    (u t : ℝ) (n : ℕ) : Measurable (difference F a d ν i u t n) :=
  (measurable_const.mul (meshSum_meas _ _ _ _ _)).sub
    (((measurable_pi_apply i).comp (h.measurable t)).sub (measurable_const.mul
      ((measurable_pi_apply i).comp (h.measurable u))))

def remainder (a d : ℝ) (hν : 0 < ν) (i : RealMode) (u t : ℝ) (n : ℕ) :=
  OU.amplitude a d i • step a d i u t (OU.kernel (OU.damping ν 0 i) t) n -
    recent a d hν u t i

omit [IsProbabilityMeasure P] in
theorem Representation.error (h : Representation ξ a d hν B F) (hb : Driven ξ a d B)
    (i : RealMode) (hut : u ≤ t) (n : ℕ) :
    ξ.action (remainder a d hν i u t n) =ᵐ[P] difference F a d ν i u t n ∘ record B := by
  let c := OU.amplitude a d i
  let f := OU.kernel (OU.damping ν 0 i) t
  let x := ξ.action (step a d i u t f n)
  let y := ξ.action (recent a d hν u t i)
  filter_upwards [Lp.coeFn_sub (c • x) y,Lp.coeFn_smul c x,hb.mesh i hut f n,
    recent_process ξ a d hν u t,h.represents t,h.represents u] with w hw hx hy he ht hu
  rw [remainder,map_sub,map_smul,hw,Pi.sub_apply,hx,Pi.smul_apply,smul_eq_mul]
  change c * x w - y w = _
  unfold x y
  rw [hy,he i,Function.comp_apply,difference,ht,hu]

theorem remainder_limit (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (i : RealMode) (hut : u ≤ t) :
    Tendsto (remainder a d hν i u t) atTop (𝓝 0) := by
  simpa only [← recent_kernel ha hd hν i hut,sub_self] using
    (((step_limit ha hd i hut (OU.kernel_cont (OU.damping ν 0 i) t)).const_smul
      (OU.amplitude a d i)).sub_const (recent a d hν u t i))

end Kawasaki.Convolution

