import Kawasaki.RapidFourier
import Kawasaki.BesovSobolev

/-! Rapid Fourier coefficients give arbitrary Besov regularity and
summability of the weighted block norms. -/
open Finset MeasureTheory Real
noncomputable section
namespace Kawasaki

theorem summable_plane_decay : Summable (fun k : Frequency => 1/(1+freqLen k)^3) := by
  have ht (k : Frequency) : 0 ≤ 1/(1+freqLen k)^3 := by have := freqLen_nonneg k; positivity
  apply summable_of_sum_le (c := 1+8) ht
  intro S
  obtain ⟨N,hN⟩ := grid_contains S
  apply (sum_le_sum_of_subset_of_nonneg (show S ⊆ freqBox N from fun k hk => (hN _ hk).1)
    (fun k _ _ => ht k)).trans
  simpa using decay_sum N (t := 1) zero_lt_one

variable {ρ : Plane → ℝ} {u : Spectrum} {k : Frequency} {j : ℕ}

theorem Rapid.weighted (hu : Rapid u) (s : ℝ) :
    Summable (fun k => (1+freqLen k)^s * ‖u k‖) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (s+3)
  obtain ⟨C,hC,hb⟩ := hu m
  apply (summable_plane_decay.mul_left C).of_nonneg_of_le
  · intro k; have := freqLen_nonneg k; positivity
  intro k
  have hk := freqLen_nonneg k
  rw [mul_one_div,le_div_iff₀ (by positivity),mul_right_comm,
    ← Real.rpow_natCast,← Real.rpow_add (by positivity)]
  apply le_trans _ (hb k)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)

theorem Rapid.summable (hu : Rapid u) : Summable u := by
  apply Summable.of_norm
  simpa only [Real.rpow_zero,one_mul] using hu.weighted 0

theorem Cutoff.band_scale (h : Cutoff ρ) (hk : band ρ j k ≠ 0) :
    (2:ℝ)^j ≤ 2*(1+freqLen k) := by
  cases j with
  | zero => rw [pow_zero]; linarith [freqLen_nonneg k]
  | succ j =>
    have ht := lt_of_not_ge (mt h.band_lower hk)
    rw [pow_succ]
    linarith

theorem Cutoff.weight_band (h : Cutoff ρ) (s : ℝ) (k : Frequency) (j : ℕ) :
    dyadicWeight s j * |band ρ j k| ≤ 2^|s| * (1+freqLen k)^|s| := by
  have hl := freqLen_nonneg k
  by_cases hk : band ρ j k = 0
  · rw [hk,abs_zero,mul_zero]; positivity
  rw [abs_of_nonneg (h.band_nonneg _ _)]
  apply (mul_le_of_le_one_right (weight_pos _ _).le (h.band_le_one _ _)).trans
  rw [weight_rpow,← Real.mul_rpow (by norm_num) (by positivity)]
  exact (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (le_abs_self s)).trans
    (Real.rpow_le_rpow (by positivity) (h.band_scale hk) (abs_nonneg s))

theorem Rapid.besov (hu : Rapid u) (h : Cutoff ρ) (s : ℝ) :
    BesovBound ρ s u (2^|s| * ∑' k, (1+freqLen k)^|s| * ‖u k‖) := by
  intro j
  unfold blockSize
  have ht := (hu.weighted |s|).sum_le_tsum (freqBox (2^(j+1)))
    (fun k _ => by have := freqLen_nonneg k; positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 2^|s|))
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_pos _ _).le).trans
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [norm_smul,charT_norm,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    ← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.weight_band _ _ _) (norm_nonneg _)

theorem Rapid.block_summable (hu : Rapid u) (h : Cutoff ρ) (s : ℝ) :
    Summable (blockSize ρ s u) := by
  let M := 2^|s+1| * ∑' k, (1+freqLen k)^|s+1| * ‖u k‖
  have hb : BesovBound ρ (s+1) u M := hu.besov h _
  apply ((weight_summable (by norm_num : (-1:ℝ) < 0)).mul_right M).of_nonneg_of_le
    (blockSize_nonneg _ _ _)
  intro j
  rw [show (-1:ℝ) = s + (-(s+1)) by ring,weight_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb.block_le j) (weight_pos _ _).le

theorem Rapid.little (hu : Rapid u) (h : Cutoff ρ) (s : ℝ) : u ∈ Set.range (coeff h s) :=
  (little_iff_vanish h).mpr (hu.block_summable h s).tendsto_atTop_zero

end Kawasaki
