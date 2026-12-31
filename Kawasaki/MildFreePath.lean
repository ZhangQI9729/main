import Kawasaki.MildSchauder

/-! Strong continuity of the homogeneous term on every interval separated from zero. -/
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

variable {P g : Plane → ℝ} {c d γ : ℝ} {L : ℝ} {m : ℕ}
open scoped ComplexConjugate

theorem free_path (H : Cutoff ρ) (hν : 0 < ν) (hu : u 0 = 0)
    (hb : BesovBound ρ roughOrder u B) (hs : 0 < s) (T : ℝ) :
    ∃ Y : C(Icc s T,Little H (5/4)), ∀ t : Icc s T,
      coeff H (5/4) (Y t) = heat 0 (ν*t.val) u := by
  obtain ⟨K,hK,h⟩ := free_bound H hν
  have hB := hb.nonneg
  have he (t : Icc s T) : BesovBound ρ (11/8) (heat 0 (ν*t.val) u)
      (K*B*(ν/2)^(-((3:ℝ)/8))*s^(-((3:ℝ)/8))) := by
    intro j
    refine (h _ (3/8) (by norm_num) (by norm_num) _ _ hu hb _ (hs.trans_le t.property.1) j).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs t.property.1
      (by norm_num)) (by positivity)
  obtain ⟨Y,hy⟩ := continuous_field H (by norm_num : (5:ℝ)/4 < 11/8)
    ((heat_cont 0 ν u).comp continuous_subtype_val) he
  exact ⟨Y,fun t => (hy t).1⟩

end Kawasaki.Comparison

