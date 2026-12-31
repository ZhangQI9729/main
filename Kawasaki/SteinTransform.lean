import Kawasaki.TrigCylinder

/-! Finite-dimensional Fourier formulation of the coordinatewise
integration-by-parts identities. The score can depend on the entire sample. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Chaos
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u r θ : ι → ℝ} {X : Ω → ι → ℝ} {g : ι → Ω → ℝ} {i : ι} {t : ℝ}

open Complex (I)

def wave (θ x : ι → ℝ) := charWave (linearForm θ x)
def cf (P : Measure Ω) (X : Ω → ι → ℝ) (θ : ι → ℝ) :=
  ∫ z, wave θ (X z) ∂P

def moment (P : Measure Ω) (X : Ω → ι → ℝ) (θ : ι → ℝ) (F : Ω → ℝ) :=
  ∫ z, (F z:ℂ) * wave θ (X z) ∂P

@[simp] theorem wave_norm (θ x : ι → ℝ) : ‖wave θ x‖ = 1 := norm_charWave _

theorem wave_cont (θ : ι → ℝ) : Continuous (wave θ) :=
  charWave_cont.comp (linearForm θ).continuous

theorem wave_int (hX : Measurable X) (θ : ι → ℝ) :
    Integrable (fun z => wave θ (X z)) P :=
  Integrable.of_bound ((wave_cont θ).measurable.comp hX).aestronglyMeasurable _
    (ae_of_all _ fun _ => (wave_norm _ _).le)

omit [IsProbabilityMeasure P] in
theorem moment_int {F : Ω → ℝ} (hX : Measurable X) (θ : ι → ℝ) (hi : Integrable F P) :
    Integrable (fun z => (F z:ℂ)*wave θ (X z)) P := by
  simp_rw [mul_comm (↑(F _) : ℂ)]
  exact hi.ofReal.bdd_mul ((wave_cont θ).measurable.comp hX).aestronglyMeasurable
    (ae_of_all _ fun _ => (wave_norm _ _).le)

structure Stein (P : Measure Ω) (X : Ω → ι → ℝ) (u : ι → ℝ) (g : ι → Ω → ℝ) : Prop where
  positive : ∀ i, 0 < u i
  meas : Measurable X
  drift : ∀ i, Measurable (g i)
  xLp : ∀ i, MemLp (fun z => X z i) 2 P
  gLp : ∀ i, MemLp (g i) 2 P
  identity : ∀ θ i, moment P X θ (fun z => X z i) =
    (u i:ℂ) * ((θ i:ℂ)*I * cf P X θ - moment P X θ (g i))

theorem trig_identity {S : Ω → ℝ} (hX : Measurable X) (hs : Integrable S P)
    (hc : (∫ z, -sin (linearForm θ (X z))*θ i ∂P) =
      ∫ z, S z * cos (linearForm θ (X z)) ∂P)
    (hd : (∫ z, cos (linearForm θ (X z))*θ i ∂P) =
      ∫ z, S z * sin (linearForm θ (X z)) ∂P) :
    moment P X θ S = (θ i:ℂ)*I*cf P X θ := by
  rw [integral_mul_const,integral_neg] at hc
  rw [integral_mul_const] at hd
  have hi := moment_int hX θ hs
  have hw := wave_int (P := P) hX θ
  have hr (f : Ω → ℂ) (hf : Integrable f P) : (∫ z, f z ∂P).re = ∫ z, (f z).re ∂P :=
    (integral_re hf).symm
  have hj (f : Ω → ℂ) (hf : Integrable f P) : (∫ z, f z ∂P).im = ∫ z, (f z).im ∂P :=
    (integral_im hf).symm
  apply Complex.ext
  · rw [moment,hr _ hi,cf,Complex.mul_re,hr _ hw,hj _ hw]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,wave,charWave,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,zero_mul,mul_zero,sub_zero,add_zero,mul_one]
    linarith
  rw [moment,hj _ hi,cf,Complex.mul_im,hr _ hw,hj _ hw]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,wave,charWave,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero,mul_one]
  linarith

omit [IsProbabilityMeasure P] in
theorem split_score {S G : Ω → ℝ} (hX : Measurable X) (hu : 0 < u i)
    (hx : Integrable (fun z => X z i) P) (hg : Integrable G P)
    (he : ∀ z, S z = X z i / u i + G z)
    (hi : moment P X θ S = (θ i:ℂ)*I*cf P X θ) :
    moment P X θ (fun z => X z i) = (u i:ℂ) * ((θ i:ℂ)*I*cf P X θ - moment P X θ G) := by
  rw [← hi]
  have hz : (u i:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hs := (hx.div_const (u i)).add hg
  unfold moment
  rw [← integral_sub (moment_int hX θ (show Integrable S P from hs.congr
    (ae_of_all _ fun x => (he x).symm))) (moment_int hX θ hg),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [he,Complex.ofReal_add,Complex.ofReal_div]; field_simp; ring

end Kawasaki.Reversal
