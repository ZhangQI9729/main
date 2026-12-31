import Kawasaki.GridDuality

/-! Parseval control of translated differences in normalized grid L². -/
open Finset Real
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki
variable {N : ℕ} {θ : ℝ}

theorem mode_distance_sq (k : Frequency) (y : Grid N) :
    ‖mode (index N k) y - 1‖^2 ≤ 4*((1+omega k)*‖gridPoint y‖^2) := by
  have hw := omega_nonneg k
  have ht := dot_bound k (mesh N) y
  have he : scaledFirst (mesh N) y ^ 2 + scaledSecond (mesh N) y ^ 2 =
      (mesh N * freqLen (centered y))^2 := by
    rw [mul_pow,freqLen_sq]
    simp only [scaledFirst,scaledSecond,mul_pow,mul_add]
  rw [he] at ht
  have hl : mesh N * freqLen (centered y) ≤ 2*‖gridPoint y‖ := by linarith [gridPoint_len y]
  have hc := pow_le_pow_left₀ (mul_nonneg (mesh_pos N).le (freqLen_nonneg _)) hl 2
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,mode_norm,Complex.normSq_one,
    map_one,mul_one,mode_scaled k (mesh_pos N).ne',div_self (mesh_pos N).ne',one_mul]
  linarith [cos_gap_le (freqDot k (mesh N) y),mul_le_mul_of_nonneg_left hc hw,
    sq_nonneg ‖gridPoint y‖]

theorem mode_holder (hθ : 0 < θ) (hl : θ ≤ 1) (k : Frequency) (y : Grid N) :
    ‖mode (index N k) y - 1‖^2 ≤ (2*‖gridPoint y‖^θ)^2 * (1+omega k)^θ := by
  have hw := omega_weight_pos k
  let t := (1+omega k) * ‖gridPoint y‖^2
  have ht : 0 ≤ t := by unfold t; positivity
  have he : (2*‖gridPoint y‖^θ)^2 * (1+omega k)^θ = 4*t^θ := by
    unfold t
    rw [Real.mul_rpow hw.le (by positivity),mul_pow,
      ← Real.rpow_natCast_mul (norm_nonneg _) 2,← Real.rpow_mul_natCast (norm_nonneg _) _ 2,
      mul_comm ((2:ℕ):ℝ) θ]
    ring
  rw [he]
  rcases le_total t 1 with hh|hh
  · apply (mode_distance_sq k y).trans
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' ht hh hθ.le hl) (by norm_num)
  have hb : ‖mode (index N k) y - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by simp; norm_num)
  linarith [pow_le_pow_left₀ (norm_nonneg _) hb 2, Real.one_le_rpow hh hθ.le]

theorem gridShift_dft (y : Grid N) (f : Grid N → ℂ) (k : Grid N) :
    dft (gridShift y f) k = mode k y * dft f k := by
  rw [dft,dft, ← mul_div_assoc,rawFT,rawFT, mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight y)
    (fun x => mode k y * (f x * conj (mode k x)))]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have hn := norm_pos_iff.mp (show 0 < ‖mode k y‖ by simp)
  rw [Equiv.coe_addRight,gridShift,mode_add,map_mul,← Complex.inv_eq_conj (mode_norm k y)]
  field_simp

theorem gridShift_diff_dft (y : Grid N) (f : Grid N → ℂ) (k : Grid N) :
    dft (gridShift y f - f) k = (mode k y-1)*dft f k := by
  rw [sub_one_mul, ← gridShift_dft]
  simp only [dft,rawFT,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_div]

theorem gridHSq_nonneg (s : ℝ) (f : Grid N → ℂ) : 0 ≤ gridHSq s f :=
  sum_nonneg fun k _ => mul_nonneg (Real.rpow_nonneg (omega_weight_pos k).le _) (sq_nonneg _)

theorem gridL2_le_sob (hθ : 0 ≤ θ) (f : Grid N → ℂ) : gridL2Sq f ≤ gridHSq θ f := by
  rw [gridL2_fourier]
  exact sum_le_sum fun k _ => le_mul_of_one_le_left (sq_nonneg _)
    (Real.one_le_rpow (le_add_of_nonneg_right (omega_nonneg k)) hθ)

theorem gridShift_L2 (hθ : 0 < θ) (hl : θ ≤ 1) (y : Grid N) (f : Grid N → ℂ) :
    √(gridL2Sq (gridShift y f-f)) ≤ 2*‖gridPoint y‖^θ * √(gridHSq θ f) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [gridL2_fourier,mul_pow,Real.sq_sqrt (gridHSq_nonneg _ _),gridHSq,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [gridShift_diff_dft,norm_mul,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mode_holder hθ hl k y) (sq_nonneg _)

end Kawasaki
