import Kawasaki.EnergyHighLow

/-! Interpolation and gradient bounds for the three polarized tests. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}

theorem component_grad (H : Cutoff ρ) (hm : 0 < m) (h : m ≤ n) (p : Phase) :
    grad (2*n) (component ρ m p) = gradAt ρ m p := by
  symm
  apply Finset.sum_subset (cut_subset (by omega : 2*m ≤ 2*n))
  intro i _ hi
  have ht := le_of_not_ge (mt mem_cut.mpr hi)
  push_cast at ht
  simp [row,filterMode,H.zero (by positivity : 0 < (m:ℝ)) ht]

theorem three_grad (H : Cutoff ρ) (hm : 0 < m) (h : 2*m ≤ n) (p : Phase) :
    one (liftLow ρ m n p)^2 + one (slice ρ n p)^2 + one (offsetWave ρ m n p)^2 ≤
      12*gradAt ρ n p := by
  have h' : m ≤ n := by omega
  have hN : 2*n ≤ quadN n := by unfold quadN; omega
  have hg := component_grad H hm h' p
  have he := one_le_grad hN (component ρ m p)
  have hu := one_le_grad hN (filterDiff ρ m n p)
  have hd : grad (2*n) (filterDiff ρ m n p) ≤
      2*(grad (2*n) (component ρ m p) + gradAt ρ n p) := grad_sub _ _ _
  rw [liftLow_eq H hm h',offsetWave_eq H hm h']
  linarith [grad_nested H hm h p,slice_one ρ n p]

def Interpolates (p : Phase) (e : Grid N → ℝ) :=
  two e ^ 4 ≤ ‖p‖^2 * one e ^ 2

theorem interpolate (H : Cutoff ρ) (hm : 0 < m) (h : m ≤ n) (p : Phase) :
    Interpolates p (liftLow ρ m n p) ∧ Interpolates p (slice ρ n p) ∧
    Interpolates p (offsetWave ρ m n p) := by
  have hi (a : RealMode → ℝ) (ha : mass (2*n) a ≤ ‖p‖^2) :
      Interpolates p (waves (2*n) (quadN n) a) :=
    (waves_interp (by unfold quadN; omega) a).trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  rw [liftLow_eq H hm h,offsetWave_eq H hm h]
  exact ⟨hi _ (component_mass H m _ p),hi _ (component_mass H n _ p),
    hi _ (filterDiff_mass H m n _ p)⟩

end Kawasaki.Energy

