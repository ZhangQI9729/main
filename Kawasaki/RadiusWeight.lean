import Kawasaki.RadiusVariance
import Kawasaki.RadiusLittle

/-! The common logarithmic magnitude and the variation of the renormalization constant. -/
open MeasureTheory Filter Finset Real
open scoped Topology NNReal ComplexConjugate
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {J R s D : ℝ} {N : ℕ}
namespace Cutoff
variable (h : Cutoff ρ)
include h

open Chaos

omit h in
theorem variance_smooth (ρ : Plane → ℝ) (D : ℝ) (i : ℕ) :
    varianceAt ρ D false i = smoothVariance ρ D i := by
  have he : ⌈2*(i:ℝ)⌉₊ = 2*i := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul,Nat.ceil_natCast]
  rw [varianceAt,he]
  rfl

theorem variance_growth (hD : 0 < D) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 1 ≤ i → |smoothVariance ρ D i| ≤ C*(i:ℝ)^s := by
  have hv : 0 < scale D := by unfold scale; positivity
  have hh := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 5)
  refine ⟨scale D * (8 * (1 + log 5 + 1/s)),by positivity,fun i hi => ?_⟩
  have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  obtain ⟨ha,hb⟩ := (both_log h hD hi).2
  rw [abs_of_nonneg ((mul_nonneg hv.le (Real.log_nonneg hi')).trans ha)]
  apply hb.trans
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hv.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hx := Real.log_le_rpow_div (Nat.cast_nonneg (α := ℝ) i) hs
  rw [add_mul,one_div,inv_mul_eq_div]
  exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_rpow hi' hs.le)) hx

end Cutoff

end Kawasaki

