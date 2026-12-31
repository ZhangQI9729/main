import Kawasaki.AnnulusScale

/-! §5. The annular average is outside the interaction range of both endpoints,
including when the bond crosses the coordinate cut. -/
open Real
noncomputable section
namespace Kawasaki
variable {N L : ℕ} {F : Plane → ℝ} {γ R : ℝ}

/-- The continuous function can be normalized before lattice sampling since
sampling divides by the discrete mass. Only the stated support bounds are used. -/
structure AnnularProfile (F : Plane → ℝ) : Prop extends RadialProfile F 2 where
  inner : ∀ x, F x ≠ 0 → 1 < x.1^2+x.2^2

def annularWeight (F : Plane → ℝ) (L : ℕ) {N : ℕ} (z : Grid N) :=
  sampled F (L:ℝ)⁻¹ z

theorem index_axes (k : Frequency) (N : ℕ) :
    index N k = k.1 • axes N 0 + k.2 • axes N 1 := by
  ext <;> simp [index, axes, zsmul_eq_mul]

theorem AnnularProfile.support_axes (h : AnnularProfile F) (hL : 0 < L) {z : Grid N}
    (hz : annularWeight F L z ≠ 0) :
    ∃ i j : ℤ, i.natAbs ≤ 2*L ∧ j.natAbs ≤ 2*L ∧ z = i • axes N 0 + j • axes N 1 := by
  have hbox : InBox (2*L) (centered z) := by
    apply point_in_box (by positivity : 0 < (L:ℝ)⁻¹)
    apply (h.box _ (sampled_ne hz)).trans
    push_cast
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact le_of_eq (by field_simp)
  exact ⟨_,_,hbox.1,hbox.2, (centered_cast z).symm.trans (index_axes (centered z) N)⟩

theorem AnnularProfile.far (h : AnnularProfile F) (hL : 0 < L) {z : Grid N}
    (hz : annularWeight F L z ≠ 0) (hγ : 0 < γ) :
    γ*L/2 < ‖samplePoint γ (centered z)‖ := by
  let y := samplePoint (L:ℝ)⁻¹ (centered z)
  have hy : 1 < y.1^2 + y.2^2 := h.inner _ (sampled_ne hz)
  have he : 1/2 < ‖y‖ := by
    by_contra! ht
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at ht
    obtain ⟨h1,h2⟩ := ht
    have ha := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hb := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at ha hb
    linarith
  have hs : samplePoint γ (centered z) = (γ*L) • y := by
    ext <;> simp [samplePoint, y] <;> field_simp
  rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < γ*L), div_eq_mul_one_div]
  exact mul_lt_mul_of_pos_left he (by positivity)

theorem AnnularProfile.separated (h : AnnularProfile F) (hL : 0 < L) {z : Grid N}
    (hz : annularWeight F L z ≠ 0) (hγ : 0 < γ)
    {K : Kac (Grid N)} (hk : K.Supported γ R) (ht : K.TranslationInvariant)
    (hbox : |R|+γ ≤ γ*N) (hr : |R|+γ < γ*L/2)
    {d : Frequency} (hd : ‖samplePoint γ d‖ ≤ γ) (x : Grid N) :
    K.K (x+index N d) (x+z) = 0 ∧ x+index N d ≠ x+z := by
  have hf := h.far hL hz hγ
  have hfar : |R| < ‖samplePoint γ (centered (z - index N d))‖ := by
    by_contra! hle
    have hsmall := (norm_add_le (samplePoint γ (centered (z-index N d)))
      (samplePoint γ d)).trans (add_le_add hle hd)
    have hw := centered_plus (z - index N d) d hγ (hsmall.trans hbox)
    rw [sub_add_cancel] at hw
    rw [hw, samplePoint_add] at hf
    exact not_lt.mpr (hsmall.trans hr.le) hf
  have he : K.K (x+index N d) (x+z) = K.K 0 (z-index N d) := by
    have hy := ht 0 (z-index N d) (x+index N d)
    rw [zero_add, show z-index N d+(x+index N d)=x+z by abel] at hy
    exact hy
  constructor
  · rw [he]
    exact by_contra fun hne => (not_lt.mpr (box_of_disk
      (x := samplePoint γ (centered (z-index N d))) (hk _ hne))) hfar
  · intro ha
    have hdz := add_left_cancel ha
    rw [hdz, sub_self, centered_zero, samplePoint_zero, norm_zero] at hfar
    exact not_lt.mpr (abs_nonneg _) hfar

end Kawasaki
