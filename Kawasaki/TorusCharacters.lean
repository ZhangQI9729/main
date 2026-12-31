import Kawasaki.TorusGrid

/-! Estimates for unit coordinate frequencies on the continuous torus. -/
open Finset UnitAddTorus Real
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki

theorem charT_translate (k : Frequency) (v w : Torus) :
    charT k (v+w) = charT k v * charT k w := by
  simp only [charT, mFourier, ContinuousMap.coe_mk, fourier_apply, Pi.add_apply,
    smul_add, AddCircle.toCircle_add, Circle.coe_mul, prod_mul_distrib]

@[simp] theorem charT_origin (k : Frequency) : charT k 0 = 1 := by
  simp only [charT, mFourier, ContinuousMap.coe_mk, Pi.zero_apply, fourier_eval_zero,
    prod_const_one]

theorem charT_sub (k : Frequency) (v w : Torus) :
    charT k (v-w) = charT k v * conj (charT k w) := by
  rw [sub_eq_add_neg, charT_translate, ← charT_neg]
  simp only [charT, mFourier, ContinuousMap.coe_mk,
    show coord (-k) = -coord k by ext i; simp [coord, apply_ite Neg.neg], Pi.neg_apply, fourier_apply, smul_neg, neg_smul]

theorem charT_axis (v : Torus) (i : Fin 2) :
    charT (axisIndex i) v = fourier (1:ℤ) (v i) := by
  fin_cases i <;>
    simp only [charT, mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, axisIndex, coord,
      Fin.zero_eta, Fin.mk_one, if_true, one_ne_zero, if_false, fourier_zero, mul_one, one_mul]

theorem circle_phase_lower (v : UnitAddCircle) : 4*‖v‖ ≤ ‖fourier 1 v - 1‖ := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective v
  let s := t - round t
  have he : (t:UnitAddCircle) = (s:UnitAddCircle) := by
    unfold s; rw [AddCircle.coe_sub, circle_int, sub_zero]
  change 4*‖(t:UnitAddCircle)‖ ≤ ‖fourier 1 (t:UnitAddCircle) - 1‖
  rw [UnitAddCircle.norm_eq, he]
  have hs : |s| ≤ 1/2 := abs_sub_round _
  have hπ : |π*s| ≤ π/2 := by
    rw [abs_mul, abs_of_pos pi_pos]; linarith [mul_le_mul_of_nonneg_left hs pi_pos.le]
  have hh : 2*|s| ≤ |sin (π*s)| := by
    apply le_trans _ (mul_abs_le_abs_sin hπ)
    rw [abs_mul, abs_of_pos pi_pos]; exact le_of_eq (by field_simp)
  have hr : (fourier 1 (s:UnitAddCircle)).re = 1-2*sin (π*s)^2 := by
    rw [fourier_coe_apply, show (2:ℂ)*π*Complex.I*((1:ℤ):ℂ)*s/((1:ℝ):ℂ) =
      ((2*(π*s):ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, cos_two_mul']
    linarith [sin_sq_add_cos_sq (π*s)]
  have hn : ‖fourier 1 (s:UnitAddCircle)‖ = 1 := Circle.norm_coe _
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, hn,
    Complex.normSq_one, map_one, mul_one, hr]
  have ht := pow_le_pow_left₀ (by positivity) hh 2
  rw [sq_abs] at ht
  change (4 * |s|)^2 ≤ _
  rw [mul_pow, sq_abs] at ht ⊢
  linarith

theorem axis_phase (v : Torus) :
    ∃ i, 4*‖v‖ ≤ ‖charT (axisIndex i) v - 1‖ := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => ‖v i‖) univ_nonempty
  have hv := (pi_norm_le_iff_of_nonneg (norm_nonneg (v i))).mpr (fun j => hi j (mem_univ j))
  exact ⟨i, by rw [charT_axis]; exact (mul_le_mul_of_nonneg_left hv
    (by norm_num : (0:ℝ)≤4)).trans (circle_phase_lower _)⟩

end Kawasaki
