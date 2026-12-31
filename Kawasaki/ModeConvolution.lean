import Kawasaki.VariationFormula

/-! Reconstruction of the complex convolution from the scalar
equations in the orthonormal real basis. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

open scoped ComplexConjugate
open RealMode

def convolution (ν t : ℝ) (F : ℝ → Spectrum) (k : Frequency) :=
  -(omega k:ℂ) * ∫ r in Ioc 0 t, (relax (ν*omega k^2) t r:ℂ) * F r k

theorem convolution_zero (ν t : ℝ) (F : ℝ → Spectrum) : convolution ν t F 0 = 0 := by
  simp [convolution,omega_len]

theorem omega_neg (k : Frequency) : omega (-k) = omega k := by
  rw [omega_len,omega_len,freqLen_neg]

theorem convolution_real (hF : ∀ᵐ r ∂timeLaw t, RealSpectrum (F r)) (ν : ℝ) :
    RealSpectrum (convolution ν t F) := by
  intro k
  rw [convolution,convolution,map_mul,map_neg,Complex.conj_ofReal,omega_neg,
    ← integral_conj]
  apply congrArg (-(omega k:ℂ) * ·)
  apply integral_congr_ae
  filter_upwards [hF] with r hr
  rw [hr,map_mul,Complex.conj_ofReal]

theorem convolution_bound (ν t : ℝ) (F : ℝ → Spectrum) :
    MildBound ν t (convolution ν t F) F := by
  intro k
  rw [convolution,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (omega_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_)
    (omega_nonneg _)
  apply integral_congr_ae
  filter_upwards with r
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (relax_pos _ _ _)]

theorem convolution_read (hν : 0 ≤ ν) (hi : ∀ k, Integrable (fun r => F r k) (timeLaw t))
    (i : RealMode) :
    RealMode.read (convolution ν t F) i =
      -rate i * ∫ r in Ioc 0 t, relax (ν*rate i^2) t r * RealMode.read (F r) i := by
  let w (r) := (relax (ν*rate i^2) t r:ℂ)
  have hw : Continuous w := Complex.continuous_ofReal.comp (relax_cont _ _)
  have hj : Integrable (fun r => w r * F r (-i.1.val)) (timeLaw t) := by
    refine (hi _).bdd_mul (c := 1) hw.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [show w r = _ from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (relax_pos _ _ _)]
    exact relax_le (by positivity) hr.2
  have hr := (hj.const_mul (phase i.2))
  have he := integral_re hr
  rw [integral_const_mul] at he
  rw [RealMode.read,convolution,omega_neg,mul_left_comm,← Complex.ofReal_neg,Complex.re_ofReal_mul]
  refine congrArg ((-rate i) * ·) (he.symm.trans ?_)
  apply integral_congr_ae
  filter_upwards with r
  change (phase i.2 * ((relax (ν*rate i^2) t r:ℂ) * F r (-i.1.val))).re = _
  rw [mul_left_comm,Complex.re_ofReal_mul]
  rfl

theorem from_real_modes (hν : 0 ≤ ν) (hi : ∀ k, Integrable (fun r => F r k) (timeLaw t))
    (hF : ∀ᵐ r ∂timeLaw t, RealSpectrum (F r)) (hr : RealSpectrum z) (hz : z 0 = 0)
    (he : ∀ i, RealMode.read z i =
      -rate i * ∫ r in Ioc 0 t, relax (ν*rate i^2) t r * RealMode.read (F r) i) :
    MildBound ν t z F := by
  have hh : RealMode.read z = RealMode.read (convolution ν t F) :=
    funext fun i => (he i).trans (convolution_read hν hi i).symm
  have hu : z = convolution ν t F := by
    refine (assemble_read hr).symm.trans ?_
    rw [hz,hh,← convolution_zero ν t F,assemble_read (convolution_real hF ν)]
  rw [hu]
  exact convolution_bound _ _ _

end Kawasaki.Comparison

