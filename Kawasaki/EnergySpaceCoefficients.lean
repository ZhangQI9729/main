import Kawasaki.EnergySpaceLimit

/-! Fourier coefficients of the L⁴ representative. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}

def transform4 (f : Space4) := transform (fun v => (f v : ℂ))

theorem four_int (f : Space4) (k : Frequency) :
    Integrable (fun v => (f v : ℂ) * conj (charT k v)) haarTorus := by
  refine ((Lp.memLp f).integrable (by norm_num)).norm.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).mul
      (Complex.continuous_conj.comp (charT k).continuous).aestronglyMeasurable)
  exact ae_of_all _ fun _ => by simp

theorem transform4_cont (k : Frequency) : Continuous (fun f : Space4 => transform4 f k) := by
  apply LipschitzWith.continuous (K := 1)
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro f g
  simp only [NNReal.coe_one,one_mul,transform4,transform]
  rw [← integral_sub (four_int f k) (four_int g k)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have he : (∫ v, ‖(f v : ℂ)*conj (charT k v) - (g v : ℂ)*conj (charT k v)‖ ∂haarTorus) =
      ∫ v, ‖(f-g) v‖ ∂haarTorus := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g] with v hv
    rw [hv,Pi.sub_apply,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real]
    simp
  rw [he,← lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable _),
    ← toReal_eLpNorm (Lp.aestronglyMeasurable _),Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable _))

theorem profile_coeff (H : Cutoff ρ) (hJ : 0 < J) (p : Phase) :
    transform4 (profile ρ J p) = cutSpectrum ρ J (spectrum 0 p) := by
  rw [← low_fourier H hJ]
  funext k
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ) haarTorus
    (lowReal ρ J p)] with v hv
  simp only [profile,hv,lowReal_eq H]

theorem H1.coefficients (h : H1 p) (H : Cutoff ρ) :
    transform4 (function4 ρ p) = spectrum 0 p := by
  funext k
  apply tendsto_nhds_unique (((transform4_cont k).tendsto _).comp (h.converges H))
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (freqLen k))] with J hJ hk
  simp only [Function.comp_apply,profile_coeff H hJ,cutSpectrum,
    H.one (by positivity : 0 < (J:ℝ)) hk,Complex.ofReal_one,one_mul]

end Kawasaki.Energy

