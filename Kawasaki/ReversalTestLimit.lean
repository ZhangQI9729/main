import Kawasaki.ReversalDirection
import Kawasaki.DistributionContinuity
import Kawasaki.RadiusMask
import Mathlib.Analysis.Normed.Group.Tannery

/-! The projected direction converges in H³, and in every other Sobolev norm, for real radii. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M s K : ℝ} {z : Spectrum}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}
open Chaos
variable (H : Cutoff ρ) (φ : TorusDist.Test) (b : Bool)

def filterTest (ρ : Plane → ℝ) (φ : TorusDist.Test) (b : Bool) (R : ℝ) : TorusDist.Test :=
  ⟨cutAt ρ b R (fourierT φ.val),trigSum_smooth _ _⟩

include H in
theorem filterTest_coeff {R : ℝ} (hR : 0 < R) (k : Frequency) :
    fourierT (filterTest ρ φ b R).val k = (radiusMask ρ b R k : ℂ) * fourierT φ.val k := by
  simp only [filterTest,cutAt,Chaos.project,fourierT_sum]
  split
  · rfl
  · rename_i hk
    rw [radius_support H b hR k hk,Complex.ofReal_zero,zero_mul]

def tailTest (ρ : Plane → ℝ) (φ : TorusDist.Test) (b : Bool) (R : ℝ) :=
  TorusDist.subtract (filterTest ρ φ b R) φ

include H

theorem tailTest_coeff {R : ℝ} (hR : 0 < R) (k : Frequency) :
    fourierT (tailTest ρ φ b R).val k =
      ((radiusMask ρ b R k - 1 : ℝ) : ℂ) * fourierT φ.val k := by
  have he : (tailTest ρ φ b R).val = (filterTest ρ φ b R).val - φ.val := by
    simp only [tailTest,TorusDist.subtract,TorusDist.plusTest,TorusDist.scaleTest]
    ext x : 1
    simp [sub_eq_add_neg]
  rw [he,fourierT_sub,filterTest_coeff (H := H) φ b hR,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]

theorem tailTest_le {R : ℝ} (hR : 1 ≤ R) (k : Frequency) :
    ‖fourierT (tailTest ρ φ b R).val k‖ ≤ ‖fourierT φ.val k‖ := by
  have hp := radius_pass H b (by decide : 0 < 1) (by simpa using hR)
  rw [tailTest_coeff (H := H) _ _ (zero_lt_one.trans_le hR),norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact abs_le.mpr ⟨by linarith [hp.nonneg k],by linarith [hp.le_one k]⟩

theorem tailTest_zero (k : Frequency) :
    ∀ᶠ R : ℝ in atTop, fourierT (tailTest ρ φ b R).val k = 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (freqLen k)
  have hp : 0 < n := by exact_mod_cast lt_of_le_of_lt (freqLen_nonneg k) hn
  filter_upwards [eventually_ge_atTop (n:ℝ)] with R hR
  rw [tailTest_coeff (H := H) _ _ (by exact lt_of_lt_of_le (by positivity) hR),
    (radius_pass H b hp hR).one _ hn.le,sub_self,Complex.ofReal_zero,zero_mul]

theorem test_sobolev (s : ℝ) :
    Tendsto (fun R : ℝ => ∑' k, sobTerm s (fourierT (tailTest ρ φ b R).val) k)
      atTop (𝓝 0) := by
  have hs := ((φ.property.rapid.besov H (s+1)).sobolev H (lt_add_one s)).1
  have ht : ∀ k, Tendsto (fun R => sobTerm s (fourierT (tailTest ρ φ b R).val) k)
      atTop (𝓝 (0:ℝ)) := by
    intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [tailTest_zero (H := H) φ b k] with R hR
    simp [sobTerm,hR]
  have hb : ∀ᶠ R : ℝ in atTop, ∀ k, ‖sobTerm s (fourierT (tailTest ρ φ b R).val) k‖ ≤
      sobTerm s (fourierT φ.val) k := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR k
    rw [Real.norm_eq_abs,abs_of_nonneg (sobTerm_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (tailTest_le (H := H) φ b hR k) 2)
      (Real.rpow_nonneg (omega_weight_pos _).le _)
  simpa using tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ)) hs ht hb

end Kawasaki.Reversal

