import Kawasaki.RestoredField

/-! §5. Choose the interpolation order and integer step *before* taking the
mesh limit. The loss may be any positive real number. -/
open Real
noncomputable section
namespace Kawasaki
variable {b g ε ζ : ℝ}

theorem interpolation_step (hg : 0 < g) (hb : 0 < b) (hz : 0 < ζ) :
    ∃ m : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ h : ℕ, 0 < h ∧ g ≤ h * rangeParam g b ε * ε ^ (-ζ) ∧
        ((h:ℝ) * rangeParam g b ε)^(m+2) ≤ D * rangeParam g b ε := by
  let r := min b ζ
  have hr : 0 < r := lt_min hb hz
  have hrb : r ≤ b := min_le_left _ _
  have hrz : r ≤ ζ := min_le_right _ _
  obtain ⟨m,hm⟩ := exists_nat_gt (b/r)
  have hm' : b ≤ r*((↑(m+2:ℕ)):ℝ) := by
    push_cast; linarith [(div_lt_iff₀' hr).mp hm]
  refine ⟨m,(2*g)^(m+2)/g, by positivity, ?_⟩
  intro ε he h1
  let R := ε ^ (r-b)
  have hR : 1 ≤ R := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he h1 (by linarith)
  let h := ⌈R⌉₊
  have hp : 0 < h := Nat.ceil_pos.mpr (zero_lt_one.trans_le hR)
  have hγ : 0 < rangeParam g b ε := by unfold rangeParam; positivity
  have heq : R * rangeParam g b ε = g * ε^r := by
    rw [rangeParam, mul_left_comm, show R*ε^b = ε^r by
      unfold R; rw [← Real.rpow_add he, sub_add_cancel]]
  refine ⟨h,hp,?_,?_⟩
  · have hmul : 1 ≤ ε^r * ε^(-ζ) := by
      rw [← Real.rpow_add he]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos he h1 (by linarith)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.le_ceil R) hγ.le) (by positivity : 0 ≤ ε^(-ζ)))
    rw [heq, mul_assoc]
    exact le_mul_of_one_le_right hg.le hmul
  · have hhi : (h:ℝ) ≤ 2*R :=
      (Nat.ceil_lt_add_one (zero_le_one.trans hR)).le.trans (by linarith)
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hhi hγ.le)
      (m+2)).trans ?_
    rw [mul_assoc, heq, ← mul_assoc, mul_pow, ← Real.rpow_mul_natCast he.le, rangeParam,
      ← mul_assoc, div_mul_cancel₀ _ hg.ne']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge he h1 hm') (by positivity)

theorem interpolate_combine {H B D C L X Y γ h q : ℝ}
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hD : 0 ≤ D) (hc : 1 ≤ C) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hg : 0 < g) (hL : 1 ≤ L) (hq : 0 ≤ q) (hs : g ≤ h*γ*L)
    (hy : h*|Y| ≤ C*(H + 2*B*γ^2 + q*(D*γ))) (hx : |X| ≤ |Y| + 8*B*γ^2) :
    |X| ≤ γ^2 * ((C*(1+2*B+q*D)/g + 8*B) * L * (1+H/γ)) := by
  have hC : 0 < C := by linarith
  have hp : 0 < L := by linarith
  have hh : 0 < h := pos_of_mul_pos_left (by
    rw [← mul_assoc]; exact hg.trans_le hs : 0 < h*(γ*L)) (by positivity)
  have hm : 0 ≤ H/γ := by positivity
  have hu : H + 2*B*γ^2 + q*(D*γ) ≤ (1+2*B+q*D)*(γ+H) := by
    linarith [mul_nonneg hB hH, mul_nonneg (mul_nonneg hq hD) hH,
      mul_le_mul_of_nonneg_left (show γ^2 ≤ γ by nlinarith) hB]
  let T := C*(1+2*B+q*D)/g
  have hv : |Y| ≤ γ^2*(T*L*(1+H/γ)) := by
    apply le_of_mul_le_mul_left _ hh
    apply hy.trans
    apply (mul_le_mul_of_nonneg_left hu hC.le).trans
    have hb : 0 ≤ T*(γ+H) := by unfold T; positivity
    apply le_trans _ (show T*(γ+H)*(h*γ*L) ≤ h*(γ^2*(T*L*(1+H/γ))) from
      le_of_eq (by field_simp))
    apply le_trans _ (mul_le_mul_of_nonneg_left hs hb)
    unfold T
    exact le_of_eq (by field_simp)
  have he : 8*B*γ^2 ≤ γ^2*(8*B*L*(1+H/γ)) := by
    have hmul := one_le_mul_of_one_le_of_one_le hL (le_add_of_nonneg_right hm)
    linarith [mul_le_mul_of_nonneg_left hmul (show 0 ≤ 8*B*γ^2 by positivity)]
  exact hx.trans ((add_le_add hv he).trans_eq (by unfold T; ring))

end Kawasaki
