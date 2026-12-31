import Kawasaki.WickTimeLimit

/-! The binomial identity at any fixed sharp or smooth radius, including zero. -/
open MeasureTheory Filter Finset
open scoped Topology ContDiff ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki
namespace Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a γ s t C D : ℝ}
    {u z : Spectrum} {f g : C(Torus,ℂ)} {m J : ℕ}
variable {b : Bool}
open Chaos

theorem projected_real (H : Cutoff ρ) (hu : RealSpectrum u) (b : Bool) (J : ℝ) (x : Torus) :
    ((cutAt ρ b J u x).re : ℂ) = cutAt ρ b J u x := by
  have hr : RealSpectrum (fun k => (radiusMask ρ b J k : ℂ)*u k) := by
    intro k
    simp only [radiusMask,freqLen_neg,H.cut_neg,hu k,map_mul,Complex.conj_ofReal]
  exact hr.real x _

theorem projected_add (ρ : Plane → ℝ) (b : Bool) (J : ℝ) (u z : Spectrum) :
    cutAt ρ b J (u+z) = cutAt ρ b J u + cutAt ρ b J z := by
  ext x
  simp only [cutAt,Chaos.project,trigSum_eval,Pi.add_apply,
    ContinuousMap.add_apply,mul_add,add_mul,sum_add_distrib]

theorem projected_shift (H : Cutoff ρ) (hu : RealSpectrum u) (hz : RealSpectrum z)
    (b : Bool) (J : ℝ) (m : ℕ) (D : ℝ) :
    polynomialAt ρ D m b J (u+z) = ∑ i ∈ range (m+1),
      m.choose i • ((cutAt ρ b J u)^(m-i) * polynomialAt ρ D i b J z) := by
  let f := cutAt ρ b J u
  let g := cutAt ρ b J z
  rw [polynomialAt,projected_add]
  change hermiteT m (f+g) _ = _
  ext x
  have hu' : ((f x).re : ℂ) = f x := projected_real H hu _ _ _
  have hz' : ((g x).re : ℂ) = g x := projected_real H hz _ _ _
  have hs : (((f x).re + (g x).re : ℝ) : ℂ) = (f+g) x := by
    rw [Complex.ofReal_add,hu',hz',ContinuousMap.add_apply]
  rw [← hermiteT_real hs,H_shift,Complex.ofReal_sum,ContinuousMap.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    hu',hermiteT_real hz',ContinuousMap.smul_apply,nsmul_eq_mul,ContinuousMap.mul_apply,
    ContinuousMap.pow_apply,mul_assoc]
  rfl

theorem power_shift (H : Cutoff ρ) (r : ProductRule γ s C) (D : ℝ) (m : ℕ)
    (hu : RealSpectrum u) (hz : RealSpectrum z) (b : Bool) (J : ℝ) :
    Chaos.powerAt H s D m b J (u+z) =
      translate r H m (Chaos.powerAt H γ D 1 b J u) (fun i => Chaos.powerAt H s D i b J z) := by
  apply coeff_injective H s
  obtain ⟨L,hL⟩ := coeff_additive H s
  rw [powerAt_coeff,projected_shift H hu hz,translate]
  conv_rhs => rw [← hL,map_sum]
  change transform _ = _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_nsmul,map_nsmul,hL]
  apply congrArg (fun x : Spectrum => m.choose i • x)
  symm
  refine product_smooth r (trigSum_smooth _ _) (smooth_hermite (trigSum_smooth _ _) _ _) ?_ ?_ _
  · rw [powerAt_coeff,polynomialAt,hermiteT]; rfl
  rw [powerAt_coeff]
  rfl

end Wick

end Kawasaki

