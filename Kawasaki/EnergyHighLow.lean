import Kawasaki.EnergyPolarized

/-! Low-frequency test and projection difference on the fine quadrature grid. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}

def component (ρ : Plane → ℝ) (m : ℕ) (p : Phase) := row ρ m (spectrum 0 p)

def liftLow (ρ : Plane → ℝ) (m n : ℕ) (p : Phase) :=
  waves (2*m) (quadN n) (component ρ m p)

def offsetWave (ρ : Plane → ℝ) (m n : ℕ) (p : Phase) :=
  liftLow ρ m n p - slice ρ n p

theorem liftLow_eq (H : Cutoff ρ) (hm : 0 < m) (hmn : m ≤ n) (p : Phase) :
    liftLow ρ m n p = waves (2*n) (quadN n) (component ρ m p) := by
  funext j
  exact (low_waves H hm le_rfl p j).symm.trans (low_waves H hm (by omega) p j)

theorem offsetWave_eq (H : Cutoff ρ) (hm : 0 < m) (hmn : m ≤ n) (p : Phase) :
    offsetWave ρ m n p = waves (2*n) (quadN n) (filterDiff ρ m n p) := by
  rw [offsetWave,liftLow_eq H hm hmn,filterDiff,waves_sub]; rfl

theorem offsetWave_sq (H : Cutoff ρ) (hm : 0 < m) (hmn : m ≤ n) (p : Phase) :
    let r := offsetWave ρ m n p
    two (r*r) = √(fourthGap ρ m n p) := by
  rw [offsetWave_eq H hm hmn,fourthGap,
    profile_gap H hm (hm.trans_le hmn) (by omega : 2*m ≤ 2*n) le_rfl
      (by unfold quadN; omega : 2*(2*n) ≤ quadN n) p,sqrt_sq (two_nonneg _)]

theorem component_mass (H : Cutoff ρ) (J R : ℕ) (p : Phase) :
    mass R (component ρ J p) ≤ ‖p‖^2 := by
  rw [← (phase_square p).tsum_eq]
  apply le_trans _ ((phase_square p).summable.sum_le_tsum (cut R) (fun _ _ => sq_nonneg _))
  unfold mass
  refine Finset.sum_le_sum fun i _ => ?_
  rw [component,row,spectrum_read,amplitudes,mul_left_comm,mul_pow,
    sq_sqrt (rate_pos i).le,mul_div_cancel_left₀ _ (rate_pos i).ne']
  exact filtered_le H J i _

theorem filterDiff_mass (H : Cutoff ρ) (m n R : ℕ) (p : Phase) :
    mass R (filterDiff ρ m n p) ≤ ‖p‖^2 := by
  rw [← (phase_square p).tsum_eq]
  apply le_trans _ ((phase_square p).summable.sum_le_tsum (cut R) (fun _ _ => sq_nonneg _))
  unfold mass
  refine Finset.sum_le_sum fun i _ => ?_
  have he := (mul_le_mul_iff_right₀ (rate_pos i)).mp (filter_bound H m n p i)
  rw [amplitudes,mul_pow,sq_sqrt (rate_pos i).le] at he
  rw [div_le_iff₀' (rate_pos i)]
  exact he

end Kawasaki.Energy

