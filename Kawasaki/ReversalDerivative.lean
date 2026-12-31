import Kawasaki.ReversalRealLimit
import Kawasaki.WickDirection

/-! Classical directional derivatives of cylinder functions along shifts of the field itself. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M s K : ℝ} {z : Spectrum}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}
variable {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℝ} (h : StationarySolution P Y M a d ν A χ U V)
local notation "μY" => P.map (Y.field zero_lt_one 0)
local notation "X₀" => coordinates H (-1)

theorem coefficients_shift (x y : Little H s) (t : ℝ) (k : Frequency) :
    coeff H s (x + (t:ℂ) • y) k = coeff H s x k + t * coeff H s y k := by
  have h₁ : coeff H s (x + (t:ℂ) • y) = coeff H s x + coeff H s ((t:ℂ) • y) := by
    rw [add_comm (coeff H s x),← sub_eq_iff_eq_add,← coeff_sub,add_sub_cancel_left]
  have h₂ (j : ℕ) : piece H s j ((t:ℂ) • y) = (t:ℂ) • piece H s j y := rfl
  rw [h₁,Pi.add_apply]
  congr 1
  simp only [coeff,h₂,fourierT_smul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem cylinder_shift (hf : Test f K) (j : ι → RealMode) (x y : Little H (-1)) :
    HasDerivAt (fun t : ℝ => f (X₀ (x + (t:ℂ) • y) ∘ j))
      (fderiv ℝ f (X₀ x ∘ j) (X₀ y ∘ j)) 0 := by
  let u (t : ℝ) := (X₀ x ∘ j) + t • (X₀ y ∘ j)
  have hu : HasDerivAt u (X₀ y ∘ j) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (X₀ y ∘ j)).const_add (X₀ x ∘ j)
  have he : (fun t : ℝ => f (X₀ (x + (t:ℂ) • y) ∘ j)) = f ∘ u := by
    funext t
    apply congrArg f
    funext i
    simp only [Function.comp_apply,coordinates_eq,RealMode.read,coefficients_shift,
      mul_add,Complex.add_re,u,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [mul_left_comm (phase _) (t:ℂ),Complex.re_ofReal_mul]
  rw [he]
  simpa only [show u 0 = X₀ x ∘ j by simp [u]] using
    (hf.diff (u 0)).hasFDerivAt.comp_hasDerivAt 0 hu

include h in
theorem logarithmic_derivative (ha : 0 < a) (hd : 0 < d) (hc : χ ≠ 0)
    (j : ι → RealMode) (hf : Test f K) (φ : TorusDist.Test)
    (hr : ∀ x, conj (φ.val x) = φ.val x) (hm : fourierT φ.val 0 = 0) :
    ∃ y : Little H (-1), coeff H (-1) y = fourierT φ.val ∧
      (∫ x, deriv (fun t : ℝ => f (X₀ (x + (t:ℂ) • y) ∘ j)) 0 ∂μY) =
        ∫ x, direction V a d ν A χ φ x * f (X₀ x ∘ j) ∂μY := by
  obtain ⟨y,hy⟩ := φ.property.rapid.little H (-1)
  refine ⟨y,hy,?_⟩
  rw [← smooth_ibp h ha hd hc j hf φ hr hm]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [(cylinder_shift hf j x y).deriv,coordinates_eq y,hy]

end Kawasaki.Reversal

