import Kawasaki.MatchingPaths

/-! The solution paths at exponent -1/8 determine the observed
input, with the original martingale normalization. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
variable {W W' : Type} [m : MeasurableSpace W] [m' : MeasurableSpace W']
    {P : Measure W} {P' : Measure W'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Y : FieldVersions H W} {Y' : FieldVersions H W'} {U V U' V' : WickMap H}
    {T M d : ℝ} {φ : ℕ → ℕ} {r : ℕ}

open RealMode

def trace (Y : FieldVersions H W) (w : W) (t : ℝ) := Y.state (by norm_num : (0:ℝ)<1/8) t w

def evaluation (Y : FieldVersions H W) (V : WickMap H) (w : W) (t : ℝ) := V (Y.base (w,t))

theorem trace_cont (Y : FieldVersions H W) (w : W) : Continuous (trace Y w) :=
  Y.state_cont _ _

theorem trace_coeff (Y : FieldVersions H W) (w : W) (ht : 0 ≤ t) (hs : 0 < s) :
    coeff H roughOrder (trace Y w t) = coeff H (-s) (Y.field hs t w) := by
  rw [trace,Y.state_eq _ ht]
  exact Y.consistent _ _ _ ht

theorem lower_trace (Y : FieldVersions H W) (w : W) (t : ℝ) :
    lower H (trace Y w t) = Y.base (w,t) := by
  apply coeff_injective H _
  rw [lower_coeff]
  exact congrFun (Y.state_consistent (by norm_num : (0:ℝ) < 1/8) zero_lt_one t) w

theorem mode_trace (Y : FieldVersions H W) (w : W) (t : ℝ) (i : RealMode) :
    mode i (trace Y w t) = (probe i).view H (-1) (Y.base (w,t)) := by
  rw [mode,← lower_coeff,lower_trace,RealMode.view]

theorem read_body (χ A : ℝ) (x v : Rough H) (i : RealMode) :
    RealMode.read (body χ A x v) i = χ * mode i v - A * mode i x := by
  simp only [RealMode.read,mode,body,mul_sub,Complex.sub_re]
  rw [mul_left_comm,mul_left_comm (phase _),Complex.re_ofReal_mul,Complex.re_ofReal_mul]

theorem velocity_trace (Y : FieldVersions H W) (V : WickMap H) (w : W) (ν A χ t : ℝ)
    (i : RealMode) :
    velocity ν A χ i (trace Y w t) (evaluation Y V w t) =
      Reversal.velocity V ν A χ i (Y.base (w,t)) := by
  rw [velocity,read_body,Reversal.velocity_eq,mode_trace,evaluation,
    Reversal.coordinates_eq,mode,Reversal.coordinates_eq,RealMode.view]
  ring

theorem obs_trace (Y : FieldVersions H W) (V : WickMap H) (w : W) (ν A χ t : ℝ) (i : RealMode) :
    obs ν A χ i (trace Y w) (evaluation Y V w) t = fieldMP Y V ν A χ (probe i) t w := by
  simp only [obs,velocity_trace,mode_trace]
  rfl

omit [IsProbabilityMeasure P] in
theorem trace_mass (h : FieldSolution P Y M a d ν A χ U V) (T : ℝ) :
    ∀ᵐ w ∂P, FixedMass (trace Y w) T M := by
  filter_upwards [h.mass] with w hw t ht
  exact hw _ (le_max_left _ t) (1/8) (by norm_num)

omit [IsProbabilityMeasure P] in
theorem trace_regular (h : FieldSolution P Y M a d ν A χ U V) (hc : χ ≠ 0) (ht : 0 ≤ T)
    (he : Converges P Y U V T (wickScale a d ν) φ) :
    ∀ᵐ w ∂P, Regular T (wickScale a d ν) φ (trace Y w) (evaluation Y U w) (evaluation Y V w) := by
  obtain ⟨_,_,hu,hv⟩ := h.wick hc
  filter_upwards [(hu T ht).1,(hv T ht).1,he] with w h₁ h₂ h₃
  refine ⟨trace_cont _ _,h₁,h₂,?_⟩
  filter_upwards [h₃] with r hr
  rw [lower_trace]; exact hr

end Kawasaki.Comparison

