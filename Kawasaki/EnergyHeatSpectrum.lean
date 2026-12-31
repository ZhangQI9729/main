import Kawasaki.EnergyHeatH2
import Kawasaki.RapidBlocks

/-! Exact homogeneous H² norm for the real Fourier coordinates and an absolutely summable embedding weight. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}
open Finset
variable {k : Frequency} {j m : ℕ} {U : Spectrum}

theorem highSq_spectral (n : ℕ) (p : Phase) :
    highSq n p = ∑ k ∈ disk n, (omega k * ‖spectrum 0 p k‖)^2 := by
  let g (k : Frequency) := (omega k * ‖spectrum 0 p k‖)^2
  let f (i : RealMode) := (highFactor i * p i)^2
  change (∑ i ∈ cut n, f i) = ∑ k ∈ disk n, g k
  rw [← sum_cut n g (by simp [g,spectrum,assemble_zero])]
  have hh (i : RealMode) : 2*g (address i) = f i + f (RealMode.flip i) := by
    unfold g f highFactor spectrum
    rw [mul_pow,Complex.ofReal_zero,wave_pair_norm,wave_rate]
    simp only [amplitudes,show rate (RealMode.flip i) = rate i from rfl,mul_pow,
      Real.sq_sqrt (rate_pos i).le]
    ring
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [eq_comm,mul_sum, sum_congr rfl (fun i _ => hh i),sum_add_distrib,flip_sum n f,two_mul]

theorem length_le_omega (hk : k ≠ 0) : (1+freqLen k)^2 ≤ 4*omega k := by
  have ha : 1 ≤ omega k := le_trans (by nlinarith [Real.two_le_pi]) (lowest_omega hk)
  have hb : freqLen k^2 ≤ omega k := by
    rw [omega_len]
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [Real.two_le_pi])
  nlinarith [sq_nonneg (freqLen k - 1)]

theorem embed_weight (H : Cutoff ρ) (j : ℕ) (k : Frequency) (p : Phase) :
    dyadicWeight (1/2) j * |band ρ j k| * ‖spectrum 0 p k‖ ≤
      8 * (√(1/(1+freqLen k)^3) * (omega k*‖spectrum 0 p k‖)) := by
  by_cases h : k = 0
  · simp [h,spectrum,assemble_zero]
  have hv := freqLen_nonneg k
  have hh := H.weight_band (1/2) k j
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2),← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hh
  have hl : √(1+freqLen k) = √(1/(1+freqLen k)^3) * (1+freqLen k)^2 := by
    apply le_antisymm <;> apply le_of_sq_le_sq _ (by positivity) <;>
      rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)] <;>
      exact le_of_eq (by field_simp)
  apply (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans
  rw [hl]
  have hc : √2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  calc
    _ ≤ 2*(√(1/(1+freqLen k)^3) * (4*omega k))*‖spectrum 0 p k‖ := by
      have hb := length_le_omega h
      gcongr
    _ = _ := by ring

end Kawasaki.Energy

