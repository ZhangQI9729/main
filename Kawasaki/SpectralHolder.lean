import Kawasaki.SpectralWalk
import Mathlib.Analysis.MeanInequalities

/-! Three-factor counting-measure Hölder including vanishing masses, for sharp discrete convolution bounds. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Chaos
variable {G : Type} [Fintype G] {u v w : G → ℝ} {a b c : ℝ}

theorem normalized_mass (hu : ∀ i, 0 ≤ u i) :
    (∀ i, 0 ≤ u i / ∑ j, u j) ∧ (∑ i, u i / ∑ j, u j) ≤ 1 ∧
    ∀ i (s : ℝ), u i ^ s = (u i / ∑ j, u j) ^ s * (∑ j, u j) ^ s := by
  have h := sum_nonneg (s := univ) fun i _ => hu i
  refine ⟨fun i => div_nonneg (hu i) h,?_,?_⟩
  · rw [← sum_div]
    rcases h.eq_or_lt with he|he
    · simp [← he]
    exact (div_self he.ne').le
  intro i s
  rw [← mul_rpow (div_nonneg (hu i) h) h]
  by_cases ht : (∑ j, u j) = 0
  · have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => hu j)).mp ht i (mem_univ _)
    rw [ht,hz,mul_zero]
  rw [div_mul_cancel₀ _ ht]

theorem holder_three (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c = 1) :
    ∑ i, u i ^ a * v i ^ b * w i ^ c ≤
      (∑ i, u i) ^ a * (∑ i, v i) ^ b * (∑ i, w i) ^ c := by
  obtain ⟨hu',hU,h₁⟩ := normalized_mass hu
  obtain ⟨hv',hV,h₂⟩ := normalized_mass hv
  obtain ⟨hw',hW,h₃⟩ := normalized_mass hw
  have h (i : G) := geom_mean_le_arith_mean3_weighted ha hb hc (hu' i) (hv' i) (hw' i) hs
  have hx := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hx
  have hy := (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hU ha)
    (mul_le_mul_of_nonneg_left hV hb)) (mul_le_mul_of_nonneg_left hW hc))
  simp only [mul_one,hs] at hy
  have hz := hx.trans hy
  have hn : 0 ≤ (∑ i, u i) ^ a * (∑ i, v i) ^ b * (∑ i, w i) ^ c :=
    mul_nonneg (mul_nonneg (rpow_nonneg (sum_nonneg fun i _ => hu i) _)
      (rpow_nonneg (sum_nonneg fun i _ => hv i) _)) (rpow_nonneg (sum_nonneg fun i _ => hw i) _)
  refine le_trans ?_ (mul_le_of_le_one_left hn hz)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  conv_lhs => rw [h₁ i a,h₂ i b,h₃ i c]
  apply le_of_eq
  ring

end Kawasaki.Chaos

