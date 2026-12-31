import Kawasaki.IncrementBracket

/-! A predictable multiplier needs only a second moment. Truncation
keeps the isometry estimate independent of all fourth moments. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}

omit [IsProbabilityMeasure P] in
theorem OnWindow.inc_meas (h : OnWindow P 𝓕 T M) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) : Measurable[𝓕 t] (inc M s t) :=
  (h.adapted ⟨hs.trans hst,ht⟩ le_rfl).sub (h.adapted ⟨hs,hst.trans ht⟩ hst)

namespace LinearBracket
variable (h : LinearBracket P 𝓕 T M M c) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
include h hs hst ht

theorem weight_sq (hf : Measurable[𝓕 s] F) (hi : Integrable (fun w => (F w)^2) P) :
    MemLp (fun w => F w * inc M s t w) 2 P ∧
    (∫ w, (F w * inc M s t w)^2 ∂P) ≤ (∫ w, F w ^ 2 ∂P) * ((t-s)*c) := by
  let f (j : ℕ) (w : W) := min (F w ^ 2) (j:ℝ)
  have hm (j) : Measurable[𝓕 s] (f j) := (hf.pow_const _).min measurable_const
  have hn (j w) : 0 ≤ f j w := le_min (sq_nonneg _) (Nat.cast_nonneg _)
  have hb (j w) : ‖f j w‖ ≤ (j:ℝ) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hn j w)]
    exact min_le_right _ _
  have hf' (j) := (hm j).mono (𝓕.le s) le_rfl
  have hd := (h.left.mart.inc_meas hs hst ht).mono (𝓕.le t) le_rfl
  have he := (h.left.inc_lp hs hst ht).integrable_sq
  have hu : 0 ≤ (t-s)*c := (integral_nonneg fun _ => sq_nonneg _).trans_eq (h.variance hs hst ht)
  have hl : Integrable (fun w => (F w * inc M s t w)^2) P ∧
      (∫ w, (F w * inc M s t w)^2 ∂P) ≤ (∫ w, F w ^ 2 ∂P) * ((t-s)*c) := by
    refine limit_moment (f := fun j w => f j w * (inc M s t w)^2)
      (fun j => (hf' j).mul (hd.pow_const _)) (fun j w => mul_nonneg (hn j w) (sq_nonneg _))
      (fun j => he.bdd_mul (hf' j).aestronglyMeasurable (ae_of_all P (hb j))) ?_ ?_
    · intro j
      simp_rw [sq (inc M s t _)]
      rw [h.weighted hs hst ht (hm j) (hb j)]
      exact mul_le_mul_of_nonneg_right (integral_mono
        (Integrable.of_bound (hf' j).aestronglyMeasurable _ (ae_of_all P (hb j))) hi
        (fun _ => min_le_left _ _)) hu
    intro w
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F w ^ 2))]
      with j hj
    simp only [mul_pow,f,min_eq_left hj]
  exact ⟨(memLp_two_iff_integrable_sq
    (((hf.mono (𝓕.le _) le_rfl).mul hd).aestronglyMeasurable)).mpr hl.1,hl.2⟩

end LinearBracket
end Kawasaki
