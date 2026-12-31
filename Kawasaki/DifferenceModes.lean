import Kawasaki.SourceBound

/-! The observable below is the noise read from a single
continuous field and its time-integrable Wick cube. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
variable {x y u₁ u₂ v₁ v₂ : ℝ → Rough H} {T M : ℝ} {φ : ℕ → ℕ}

open RealMode

def mode (i : RealMode) (x : Rough H) := RealMode.read (coeff H roughOrder x) i

def velocity (ν A χ : ℝ) (i : RealMode) (x v : Rough H) :=
  -(ν*rate i^2) * mode i x - rate i * RealMode.read (body χ A x v) i

def obs (ν A χ : ℝ) (i : RealMode) (x v : ℝ → Rough H) (t : ℝ) :=
  mode i (x t) - mode i (x 0) - ∫ r in (0:ℝ)..t, velocity ν A χ i (x r) (v r)

theorem read_sub (i : RealMode) (u v : Spectrum) :
    RealMode.read (u-v) i = RealMode.read u i - RealMode.read v i := by
  simp only [RealMode.read,Pi.sub_apply,mul_sub,Complex.sub_re]

theorem mode_cont (H : Cutoff ρ) (i : RealMode) : Continuous (mode (H := H) i) :=
  (RealMode.read_cont i).comp (continuous_pi (coeff_cont H _))

theorem velocity_cont (H : Cutoff ρ) (ν A χ : ℝ) (i : RealMode) :
    Continuous (fun z : Rough H × Rough H => velocity ν A χ i z.1 z.2) := by
  have hc : Continuous (fun z : Rough H × Rough H => body χ A z.1 z.2) :=
    continuous_pi fun k => (continuous_const.mul ((coeff_cont _ _ _).comp continuous_snd)).sub
      (continuous_const.mul ((coeff_cont _ _ _).comp continuous_fst))
  exact (continuous_const.mul ((mode_cont H i).comp continuous_fst)).sub
    (continuous_const.mul ((RealMode.read_cont _).comp hc))

theorem vel_int (h : Regular T D φ x u₁ v₁) (ν A χ : ℝ) (i : RealMode) :
    Integrable (fun r => velocity ν A χ i (x r) (v₁ r)) (timeLaw T) := by
  have hx : Integrable (fun r => mode i (x r)) (timeLaw T) :=
    (time_cont_lp ((mode_cont H i).comp h.cont).continuousOn T).integrable (by norm_num)
  have hv : Integrable (fun r => RealMode.read (body χ A (x r) (v₁ r)) i) (timeLaw T) :=
    ((body_int h χ A (-i.1.val)).const_mul (phase i.2)).re
  exact (hx.const_mul _).sub (hv.const_mul _)

theorem vel_interval (h : Regular T D φ x u₁ v₁) (ν A χ : ℝ) (i : RealMode) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun r => velocity ν A χ i (x r) (v₁ r)) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    ((vel_int h ν A χ i).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl))

theorem obs_cont (h : Regular T D φ x u₁ v₁) (ν A χ : ℝ) (i : RealMode) (ht : 0 ≤ T) :
    ContinuousOn (obs ν A χ i x v₁) (Icc 0 T) := by
  apply ContinuousOn.sub (((mode_cont H i).comp h.cont).continuousOn.sub continuousOn_const)
  rw [← uIcc_of_le ht]
  exact intervalIntegral.continuousOn_primitive_interval' (vel_interval h _ _ _ _ ⟨ht,le_rfl⟩)
    (by simp)

theorem vel_sub (ν A χ : ℝ) (i : RealMode) (x y v₁ v₂ : ℝ → Rough H) (r : ℝ) :
    velocity ν A χ i (x r) (v₁ r) - velocity ν A χ i (y r) (v₂ r) =
      -(ν*rate i^2) * (mode i (x r) - mode i (y r)) -
        rate i * RealMode.read (source χ A x y v₁ v₂ r) i := by
  rw [velocity,velocity,source,read_sub]
  ring

end Kawasaki.Comparison

