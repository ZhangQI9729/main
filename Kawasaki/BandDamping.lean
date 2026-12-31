import Kawasaki.DifferenceControl

/-! L¹ Fourier size and damping on one dyadic band. A factor
2^j in the inverse estimate is harmless for the difference equation. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}

open Finset

def width (j : ℕ) := (2:ℝ)^j
def shell (j : ℕ) := freqBox (2^(j+1))

theorem width_ge (j : ℕ) : 1 ≤ width j := one_le_pow₀ (by norm_num)

theorem width_pos (j : ℕ) : 0 < width j := zero_lt_one.trans_le (width_ge j)

theorem shell_card (j : ℕ) : ((shell j).card : ℝ) ≤ (5*width j)^2 := by
  rw [shell,card_freqBox]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  rw [pow_succ]
  unfold width
  linarith [one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2)]

theorem band_rate (h : Cutoff ρ) (hk : k ≠ 0) (hb : band ρ j k ≠ 0) :
    width j ^ 2 ≤ omega k ∧ omega k ≤ 16*π^2*width j ^ 2 := by
  have hl : width j ≤ 2*freqLen k := by
    cases j with
    | zero => simp only [width,pow_zero]; linarith [unit_frequency hk]
    | succ n =>
      have ht : (2:ℝ)^n < freqLen k := lt_of_not_ge (fun h' => hb (h.band_lower h'))
      unfold width; rw [pow_succ]; linarith
  have hu : freqLen k ≤ 2*width j := le_of_not_ge (fun h' => hb (h.band_upper h'))
  rw [omega_len]
  constructor
  · apply (pow_le_pow_left₀ (width_pos _).le hl 2).trans
    rw [mul_pow,show (2:ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
      (one_le_pow₀ (by linarith [Real.two_le_pi]))) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (freqLen_nonneg _) hu 2)
    (by positivity : 0 ≤ 4*π^2)).trans_eq (by ring)

theorem band_mass (h : Cutoff ρ) (j : ℕ) (u : Spectrum) :
    ∑ k ∈ shell j, ‖(band ρ j k:ℂ)*u k‖ ≤ 5*width j * ‖block ρ j u‖ := by
  let F := block ρ j u
  have hp : ∑ k ∈ shell j, ‖fourierT F k‖^2 ≤ ‖F‖^2 :=
    (((parseval_torus F).summable.sum_le_tsum (shell j) (fun _ _ => sq_nonneg _)).trans_eq
      (parseval_torus F).tsum_eq).trans (torusL2Sq_le _)
  have hr := sq_sum_le_card_mul_sum_sq (s := shell j) (f := fun k => ‖fourierT F k‖)
  have he := hr.trans (mul_le_mul (shell_card j) hp (by positivity) (by positivity))
  rw [← mul_pow] at he
  simp only [F,h.block_coeff] at he
  have := width_pos j
  exact le_of_sq_le_sq he (by positivity)

theorem block_from_sum (j : ℕ) (u : Spectrum) :
    ‖block ρ j u‖ ≤ ∑ k ∈ shell j, ‖(band ρ j k:ℂ)*u k‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun v => ?_
  rw [block,trigSum_eval]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun k _ => by simp)

end Kawasaki.Comparison

