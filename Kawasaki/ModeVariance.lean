import Kawasaki.ModeInverse
import Kawasaki.RapidBlocks

/-! Square summability of the zero-mean free covariance in dimension two. -/
open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate NNReal ENNReal
noncomputable section
namespace Kawasaki
variable {D a d ν A M : ℝ} {k : Frequency} {i : RealMode}
namespace RealMode

def weight (D : ℝ) (i : RealMode) := (D*rate i)⁻¹

theorem weight_pos (hD : 0 < D) (i : RealMode) : 0 < weight D i :=
  inv_pos.mpr (mul_pos hD (rate_pos i))

theorem weight_freq (D : ℝ) (i : RealMode) :
    freeVariance D (address i) = weight D i := by
  rw [freeVariance,if_neg (address_ne i),weight,rate,omega_len,omega_len,address_length]

def counterterm (D : ℝ) (J : ℕ) := ∑ k ∈ disk J, freeVariance D k

theorem counterterm_eq (D : ℝ) (J : ℕ) :
    counterterm D J = ∑ i ∈ cut J, weight D i := by
  rw [counterterm,← sum_cut _ _ (by simp [freeVariance])]
  simp_rw [weight_freq]

theorem weight_decay (hD : 0 < D) (i : RealMode) :
    weight D i^2 ≤ (8/(D*(4*π^2))^2) * (1/(1+freqLen (address i))^3) := by
  have h := unit_frequency i.1.nonzero
  have h0 : 0 < freqLen i.1.val := zero_lt_one.trans_le h
  rw [weight,rate,omega_len,address_length]
  have hb : (1+freqLen i.1.val)^3 ≤ 8 * freqLen i.1.val ^ 4 := calc
    _ ≤ (2*freqLen i.1.val)^3 := by gcongr; linarith
    _ = 8 * freqLen i.1.val ^ 3 := by ring
    _ ≤ _ := by gcongr <;> first | exact h | norm_num
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg (D * (4*π^2)))]

theorem weight_sum (hD : 0 < D) : Summable (fun i => weight D i^2) :=
  ((summable_plane_decay.comp_injective address_inj).mul_left (8/(D*(4*π^2))^2)).of_nonneg_of_le
    (fun _ => sq_nonneg _) (weight_decay hD)

end RealMode
end Kawasaki
