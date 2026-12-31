import Kawasaki.Overlap

/-! Choice of an integer translation that produces a visible phase shift
uniformly up to the edge of the frequency box. -/
open Real
noncomputable section
namespace Kawasaki
variable {N : ℕ}

theorem mode_nsmul (k a : Grid N) (j : ℕ) :
    mode k (j • a) = mode k a ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [succ_nsmul, mode_add, ih, pow_succ]

theorem axis_half {k : Frequency} (h : InBox N k) (i : Fin 2) :
    mesh N * |(coord k i:ℝ)| ≤ 1/2 := by
  have hl := frequency_half h i
  rw [angle, abs_mul, abs_mul, abs_of_pos pi_pos, abs_of_pos (mesh_pos N)] at hl
  apply le_of_mul_le_mul_left _ pi_pos
  linarith

theorem translated_mode_lower (k : Frequency) (i : Fin 2) (j : ℕ)
    (h : j * (mesh N * |(coord k i:ℝ)|) ≤ 1/2) :
    4 * j * (mesh N * |(coord k i:ℝ)|) ≤
      ‖mode (index N k) (j • axes N i) - 1‖ := by
  let t := (j:ℝ) * (angle k i * mesh N)
  have he := mesh_pos N
  have ht : |t| = π * (j * (mesh N * |(coord k i:ℝ)|)) := by
    unfold t angle
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos pi_pos, abs_of_pos he,
      abs_of_nonneg (Nat.cast_nonneg _)]
    ring
  have hd : |t| ≤ π/2 := by
    rw [ht]; linarith [mul_le_mul_of_nonneg_left h pi_pos.le]
  have hl : 2 * j * (mesh N * |(coord k i:ℝ)|) ≤ |sin t| := by
    apply le_trans _ (mul_abs_le_abs_sin hd)
    rw [ht]; exact le_of_eq (by field_simp)
  have hm : mode (index N k) (j • axes N i) =
      Complex.exp (((2*t:ℝ) : ℂ) * Complex.I) := by
    rw [mode_nsmul, mode_axis, ← Complex.exp_nat_mul]
    congr 1
    unfold t
    push_cast
    ring
  have hr : (mode (index N k) (j • axes N i)).re = 1-2*sin t^2 := by
    rw [hm, Complex.exp_ofReal_mul_I_re, cos_two_mul']
    linarith [sin_sq_add_cos_sq t]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, mode_norm,
    Complex.normSq_one, map_one, mul_one, hr]
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  rw [sq_abs] at hs
  linarith

theorem choose_shift {u γ δ : ℝ} (hγ : 0 < γ) (hd : γ ≤ δ) (hd1 : δ ≤ 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1/2) :
    ∃ j : ℕ, j*γ ≤ δ ∧ j*u ≤ 1/2 ∧ δ*min (2*u/γ) 1 ≤ 4*j*u := by
  rcases hu.eq_or_lt with h|h
  · subst u; exact ⟨0, by simp [hγ.le.trans hd], by norm_num, by norm_num⟩
  let r := min (δ/γ) ((1/2)/u)
  have hr : 1 ≤ r := le_min ((one_le_div hγ).mpr hd) ((one_le_div h).mpr hu1)
  let j := ⌊r⌋₊
  have hj : (1:ℝ) ≤ j := by exact_mod_cast Nat.floor_pos.mpr hr
  have hlow : r ≤ 2*j := by linarith [show r < j+1 from Nat.lt_floor_add_one r]
  have hh := le_min_iff.mp (Nat.floor_le (zero_le_one.trans hr))
  refine ⟨j, (le_div_iff₀ hγ).mp hh.1, (le_div_iff₀ h).mp hh.2, ?_⟩
  rcases min_choice (δ/γ) ((1/2)/u) with he|he
  · have h' : δ/γ ≤ 2*j := he ▸ hlow
    apply (mul_le_mul_of_nonneg_left (min_le_left _ _) (hγ.le.trans hd)).trans
    rw [show δ*(2*u/γ) = (δ/γ)*(2*u) by ring]
    linarith [mul_le_mul_of_nonneg_right h' hu]
  · have h' : (1/2)/u ≤ 2*j := he ▸ hlow
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (hγ.le.trans hd)).trans
    linarith [(div_le_iff₀ h).mp h']

theorem Kac.gap_both (K : Kac (Grid N)) {γ δ : ℝ} (hγ : 0 < γ)
    (hd : γ ≤ δ) (hd1 : δ ≤ 1)
    (hshift : ∀ i : Fin 2, ∀ j : ℕ, j*γ ≤ δ → shiftCost (K.K 0) (j • axes N i) ≤ 1/2)
    {k : Frequency} (h : InBox N k) {r : ℝ} (hr : r^2 = 1) :
    (δ * min (mesh N / γ * freqLen k) 1)^2 ≤ 16*(1-r*K.symbol (index N k)) := by
  obtain ⟨i,hi⟩ := large_axis k
  have he := mesh_pos N
  obtain ⟨j,hj,hju,hph⟩ := choose_shift hγ hd hd1
    (mul_nonneg he.le (abs_nonneg _)) (axis_half h i)
  apply le_trans _ (K.overlap_gap (hshift i j hj) _ hr)
  have hpos := hγ.trans_le hd
  have hl := freqLen_nonneg k
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans ?_ (translated_mode_lower k i j hju)
  apply le_trans _ hph
  apply mul_le_mul_of_nonneg_left _ hpos.le
  apply min_le_min_right
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hγ]
  linarith [mul_le_mul_of_nonneg_left hi he.le]

end Kawasaki
