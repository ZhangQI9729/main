import Kawasaki.EnergyWaves

/-! Discrete evaluations integrate the spectral gradient exactly. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {u v : Spectrum} {x y : Phase} {i : RealMode} {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
open Finset
open Auxiliary (cx)
variable {J N m n : ℕ} {p q : RealMode → ℝ} {f g : Grid N → ℝ}
  {C D F R B L U G Z : ℝ}

theorem wave_pair_norm (p : RealMode → ℝ) (i : RealMode) :
    ‖assemble 0 p (address i)‖^2 = (p i ^ 2 + p (RealMode.flip i) ^ 2)/2 := by
  obtain ⟨k,b⟩ := i
  cases b <;> simp [address,assemble_pos,assemble_neg,pair_norm,RealMode.flip,add_comm]

theorem wave_rate (i : RealMode) : omega (address i) = rate i := by
  rw [rate,omega_len,omega_len,address_length]

theorem waves_one (hN : J ≤ N) (p : RealMode → ℝ) :
    one (waves J N p)^2 = ∑ i ∈ cut J, (1+rate i)*p i^2 := by
  rw [one,first_sq,gridHSq]
  let F (k : Frequency) := (1+omega k)*‖assemble 0 p k‖^2
  have he : (∑ k ∈ freqBox N, (1+omega k)^(1:ℝ) * ‖dft (cx (waves J N p)) (index N k)‖^2)
      = ∑ k ∈ disk J, F k := by
    rw [sum_congr rfl (g := fun k => if k ∈ disk J then F k else 0) (fun k hk => by
      rw [rpow_one,← spec_eval _ hk,waves_spec hN]
      by_cases h : k ∈ disk J <;> simp [h,F])]
    rw [← sum_filter]
    exact congrArg (fun S => ∑ k ∈ S, F k) (by
      ext k
      exact mem_filter.trans (and_iff_right_iff_imp.mpr fun h => freqBox_mono hN
        (mem_filter.mp h).1))
  rw [he,← sum_cut J F (by simp [F,assemble_zero])]
  let f (i : RealMode) := (1+rate i)*p i^2
  have hh : ∀ i, 2*F (address i) = f i + f (RealMode.flip i) := by
    intro i
    dsimp only [F,f]
    rw [wave_pair_norm,wave_rate,show rate (RealMode.flip i) = rate i from rfl]
    ring
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [mul_sum,sum_congr rfl (fun i _ => hh i),sum_add_distrib,flip_sum J f,two_mul]

def grad (J : ℕ) (p : RealMode → ℝ) := ∑ i ∈ cut J, rate i*p i^2
def mass (J : ℕ) (p : RealMode → ℝ) := ∑ i ∈ cut J, p i^2/rate i

theorem grad_nn (J : ℕ) (p : RealMode → ℝ) : 0 ≤ grad J p :=
  sum_nonneg fun _ _ => mul_nonneg (rate_pos _).le (sq_nonneg _)

theorem mass_nn (J : ℕ) (p : RealMode → ℝ) : 0 ≤ mass J p :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (rate_pos _).le

theorem grad_le_one (hN : J ≤ N) (p : RealMode → ℝ) :
    grad J p ≤ one (waves J N p)^2 := by
  rw [waves_one hN]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (sq_nonneg _)

theorem one_le_grad (hN : J ≤ N) (p : RealMode → ℝ) :
    one (waves J N p)^2 ≤ 2 * grad J p := by
  rw [waves_one hN,grad,mul_sum]
  exact sum_le_sum fun i _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [rate_one i]) (sq_nonneg _)

theorem waves_interp (hN : J ≤ N) (p : RealMode → ℝ) :
    two (waves J N p)^4 ≤ mass J p * one (waves J N p)^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (grad_le_one hN p) (mass_nn _ _))
  let f (i : RealMode) := p i / √(rate i)
  let g (i : RealMode) := p i * √(rate i)
  have hf (i) : f i ^ 2 = p i ^ 2/rate i := by dsimp only [f]; rw [div_pow,sq_sqrt (rate_pos i).le]
  have hg (i) : g i ^ 2 = rate i*p i^2 := by dsimp only [g]; rw [mul_pow,sq_sqrt (rate_pos i).le,mul_comm]
  have he (i) : f i * g i = p i^2 := by
    have hp := rate_pos i
    dsimp only [f,g]; field_simp
  have ht := Finset.sum_mul_sq_le_sq_mul_sq (cut J) f g
  simp_rw [hf,hg,he] at ht
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,waves_two hN]
  exact ht

end Kawasaki.Energy

