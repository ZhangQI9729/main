import Kawasaki.ConvolutionLeftPath

/-! The version of a stationary convolution obtained via the integrated equation. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode JumpSystem
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν} {B : RealMode → ℝ → Ω → ℝ}
  {ρ : Plane → ℝ} {H : Cutoff ρ} {X : Ω → ℝ → RealMode → ℝ}
  {Z : Ω → C(Window T,Spectrum)}
open TopologicalSpace

def drivenMode (B : RealMode → ℝ → Ω → ℝ) (a d ν : ℝ)
    (X : Ω → ℝ → RealMode → ℝ) (w : Ω) (i : RealMode) :=
  OU.forced (fun r => scaled B a d i r w) (OU.damping ν 0 i) (X w 0 i)

omit [IsProbabilityMeasure P] in
theorem TwoSided.cont_mode (hb : TwoSided P B) (a d ν : ℝ)
    (X : Ω → ℝ → RealMode → ℝ) (w : Ω) (i : RealMode) :
    Continuous (drivenMode B a d ν X w i) :=
  OU.forced_cont (hb.scaled_cont a d i w) _ _

omit [IsProbabilityMeasure P] in
theorem TwoSided.mode_eq (hb : TwoSided P B) (a d ν : ℝ)
    (X : Ω → ℝ → RealMode → ℝ) (w : Ω) (i : RealMode) (T : ℝ) :
    OU.Equation (drivenMode B a d ν X w i) (fun r => scaled B a d i r w)
      (OU.damping ν 0 i) T :=
  OU.forced_eq (hb.scaled_cont a d i w) (hb.scaled_zero a d i w) _ _ T

omit [IsProbabilityMeasure P] in
theorem LeftLimit.forced (h : LeftLimit P B a d ν X) (hb : TwoSided P B)
    (ht : 0 ≤ t) (i : RealMode) : ∀ᵐ w ∂P, drivenMode B a d ν X w i t = X w t i := by
  obtain ⟨hi,hl⟩ := h i 0 t ht
  have hg (w : Ω) : Tendsto (fun n => left B a d ν i 0 t n w-interval X ν i 0 t w)
      atTop (𝓝 (drivenMode B a d ν X w i t-X w t i)) := by
    have hh := ((hb.mode_eq a d ν X w i t).recover (hb.cont_mode _ _ _ _ _ i)
      (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)).sub_const (interval X ν i 0 t w)
    rw [show drivenMode B a d ν X w i 0 = X w 0 i from
      OU.forced_zero (hb.scaled_zero a d i w) _ _] at hh
    simp only [left_scaled]
    convert hh using 2
    simp only [interval,OU.kernel,zero_sub,mul_neg,sub_zero]
    ring
  exact (zero_of_mean_square hi hl hg).mono fun _ hw => sub_eq_zero.mp hw

end Kawasaki.Convolution

