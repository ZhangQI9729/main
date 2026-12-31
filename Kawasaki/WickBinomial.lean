import Kawasaki.DistributionMain
import Kawasaki.CubicDifference

/-! e:wickshift on smooth real fields. Both the Hermite recurrence and the binomial coefficients hold at arbitrary degree. -/
open MeasureTheory Filter Finset
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki
namespace Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a γ s t C D : ℝ}
    {u z : Spectrum} {f g : C(Torus,ℂ)} {m J : ℕ}

theorem smooth_hermite (hf : SmoothT f) (m : ℕ) (c : ℝ) : SmoothT (hermiteT m f c) := by
  induction m using Nat.twoStepInduction with
  | zero => exact contDiff_const
  | one => exact hf
  | more n h h' => exact (hf.mul h').sub (ContDiff.const_smul (((n:ℂ)+1)*c) h)

theorem binomial (H : Cutoff ρ) (hu : RealSpectrum u) (hz : RealSpectrum z) (m : ℕ)
    (J c : ℝ) :
    hermiteT m (lowPass ρ J (u+z)) c =
      ∑ i ∈ range (m+1),
        m.choose i • ((lowPass ρ J u)^(m-i) * hermiteT i (lowPass ρ J z) c) := by
  let f := lowPass ρ J u
  let g := lowPass ρ J z
  have he : lowPass ρ J (u+z) = f+g := by
    ext x
    simp only [f,g,lowPass,trigSum_eval,cutSpectrum,Pi.add_apply,
      ContinuousMap.add_apply,mul_add,add_mul,sum_add_distrib]
  rw [he]
  ext x
  have hu' : ((f x).re : ℂ) = f x := (hu.cut H J).real x _
  have hz' : ((g x).re : ℂ) = g x := (hz.cut H J).real x _
  have hs : (((f x).re + (g x).re : ℝ) : ℂ) = (f+g) x := by
    rw [Complex.ofReal_add,hu',hz',ContinuousMap.add_apply]
  rw [← hermiteT_real hs,H_shift,Complex.ofReal_sum,ContinuousMap.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    hu',hermiteT_real hz',ContinuousMap.smul_apply,nsmul_eq_mul,ContinuousMap.mul_apply,
    ContinuousMap.pow_apply,mul_assoc]

end Wick

end Kawasaki

