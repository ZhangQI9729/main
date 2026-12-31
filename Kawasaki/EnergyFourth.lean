import Kawasaki.GridProductDual
import Kawasaki.RapidBlocks

/-! Two-dimensional H¹ to L⁴, with a constant independent of the finite grid. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {N : ℕ} {f g v w z : Grid N → ℂ} {B P U G L E : ℝ}

def second (f : Grid N → ℂ) := √(gridL2Sq f)
def first (f : Grid N → ℂ) := √(gridHSq 1 f)
def mult (l : Grid N) := 1 + omega (centered l)
def cost (f : Grid N → ℂ) (l : Grid N) := mult l * ‖dft f l‖^2

theorem mult_pos (l : Grid N) : 0 < mult l := omega_weight_pos _

theorem second_pos (f : Grid N → ℂ) : 0 ≤ second f := sqrt_nonneg _
theorem first_pos (f : Grid N → ℂ) : 0 ≤ first f := sqrt_nonneg _

theorem first_sq (f : Grid N → ℂ) : first f ^ 2 = gridHSq 1 f :=
  sq_sqrt (gridHSq_nonneg _ _)

theorem second_sq (f : Grid N → ℂ) : second f ^ 2 = gridL2Sq f :=
  sq_sqrt (by unfold gridL2Sq; positivity)

theorem cost_sum (f : Grid N → ℂ) : ∑ l, cost f l = first f ^ 2 := by
  rw [first_sq,gridHSq,sum_index]
  exact sum_congr rfl fun k hk => by rw [cost,mult,centered_index (mem_freqBox.mp hk),rpow_one]

theorem mult_decay (k : Frequency) : ((1 + omega k)⁻¹)^2 ≤ 8 * (1/(1+freqLen k)^3) := by
  have hk := freqLen_nonneg k
  have ha := omega_weight_pos k
  have hb : freqLen k ^ 2 ≤ omega k := by
    rw [omega_len]
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [Real.two_le_pi])
  by_cases ht : freqLen k ≤ 1
  · have ht' := pow_le_pow_left₀ (by linarith : 0 ≤ 1+freqLen k)
      (by linarith : 1+freqLen k ≤ 2) 3
    field_simp
    nlinarith [omega_nonneg k]
  have ht' : (1+freqLen k)^3 ≤ 8*(freqLen k^2)^2 := calc
    _ ≤ (2*freqLen k)^3 := by gcongr; linarith
    _ = 8*freqLen k^3 := by ring
    _ ≤ 8*freqLen k^4 := by gcongr <;> linarith
    _ = _ := by ring
  field_simp
  nlinarith [pow_le_pow_left₀ (sq_nonneg _) (show freqLen k ^ 2 ≤ 1+omega k by linarith) 2]

def fourthCost := √(8 * ∑' k : Frequency, 1/(1+freqLen k)^3)

theorem fourth_nn : 0 ≤ fourthCost := sqrt_nonneg _

theorem inverse_sq (N : ℕ) : ∑ l : Grid N, (mult l)⁻¹ ^ 2 ≤ fourthCost^2 := by
  rw [fourthCost,sq_sqrt (by exact mul_nonneg (by norm_num) (tsum_nonneg fun k => by have := freqLen_nonneg k; positivity)),sum_index]
  apply le_trans _ (summable_plane_decay.mul_left 8 |>.sum_le_tsum (freqBox N)
    (fun k _ => by have := freqLen_nonneg k; positivity) |>.trans_eq (tsum_mul_left))
  exact sum_le_sum fun k hk => by rw [mult,centered_index (mem_freqBox.mp hk)]; exact mult_decay k

theorem first_prod (f g : Grid N → ℂ) (k : Grid N) :
    ‖dft (f*g) k‖^2 ≤ fourthCost^2 * ∑ l, cost f l * cost g (k-l) := by
  let r l := (mult l)⁻¹ * (mult (k-l))⁻¹
  have h (l) : 0 ≤ r l := mul_nonneg (inv_nonneg.mpr (mult_pos l).le)
    (inv_nonneg.mpr (mult_pos _).le)
  have he : ∑ l, r l ≤ fourthCost^2 := by
    have hu := Real.sum_mul_le_sqrt_mul_sqrt univ (fun l => (mult l)⁻¹)
      (fun l => (mult (k-l))⁻¹)
    erw [Equiv.sum_comp (Equiv.subLeft k) (fun l => (mult l)⁻¹ ^ 2),
      Real.mul_self_sqrt (by positivity)] at hu
    exact hu.trans (inverse_sq N)
  have hc (l) : 0 ≤ cost f l * cost g (k-l) := by
    unfold cost; have := mult_pos l; have := mult_pos (k-l); positivity
  have ha (l) : ‖dft f l * dft g (k-l)‖ = √(r l) * √(cost f l * cost g (k-l)) := by
    rw [← sqrt_mul (h l),norm_mul,cost,cost]
    have hl := mult_pos l
    have hk := mult_pos (k-l)
    unfold r
    rw [show (mult l)⁻¹ * (mult (k-l))⁻¹ *
      (mult l * ‖dft f l‖^2 * (mult (k-l) * ‖dft g (k-l)‖^2)) =
        (‖dft f l‖ * ‖dft g (k-l)‖)^2 by field_simp, sqrt_sq (by positivity)]
  change ‖dft (fun x => f x*g x) k‖^2 ≤ _
  rw [dft_product]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp_rw [ha]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun l => √(r l))
    (fun l => √(cost f l * cost g (k-l)))
  simp_rw [sq_sqrt (h _),sq_sqrt (hc _)] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right he (sum_nonneg fun _ _ => hc _))

theorem fourth (f g : Grid N → ℂ) : second (f*g) ≤ fourthCost * first f * first g := by
  have hh := fourth_nn
  have := first_pos f
  have := first_pos g
  apply le_of_sq_le_sq _ (by positivity)
  rw [second_sq,gridL2_fourier,← sum_index N (fun k => ‖dft (f*g) k‖^2)]
  apply (sum_le_sum (fun k _ => first_prod f g k)).trans_eq
  rw [← mul_sum,sum_comm]
  simp_rw [← mul_sum,show ∀ l, (∑ k, cost g (k-l)) = first g ^ 2 from
    fun l => (Equiv.sum_comp (Equiv.subRight l) (cost g)).trans (cost_sum g)]
  rw [← sum_mul,cost_sum]; ring

end Kawasaki.Energy

