import Kawasaki.EnergyDiskWork

/-! Only the reference cubic leaves a residual. The growth rate uses the first and second sharp powers of the reference. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}
variable {k : Frequency} {V : ℝ}

def diskRate (H : Cutoff ρ) (C D M ν A χ : ℝ) (n : ℕ) (p : Phase) :=
  2*Energy.factor C ν A χ (fieldSize (diskBlock H D M 1 n p))
    (quadCost*‖diskBlock H D M 2 n p‖) 0

def diskError (D M : ℝ) (n : ℕ) (p : Phase) (g : Rough H) :=
  ‖approx (wide n) g - diskBlock H D M 3 n p‖^2

theorem diskRate_nn (H : Cutoff ρ) (hn : 0 < ν) (C D M A χ : ℝ) (n : ℕ) (p : Phase) :
    0 ≤ diskRate H C D M ν A χ n p :=
  mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg (by positivity) (penalty_nn _ _ le_rfl)) (by positivity))

theorem diskRate_cont (H : Cutoff ρ) (C D M ν A χ : ℝ) (n : ℕ) :
    Continuous (diskRate H C D M ν A χ n) := by
  have hh (m) : Continuous (diskBlock H D M m n) :=
    (Chaos.power_cont H _ _ _ _ _).comp (spectrum_cont M)
  unfold diskRate fieldSize Energy.factor penalty
  fun_prop

theorem Dual.disk_residual (hd : Dual ρ C) (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ)
    (hp : InBand n p) (hg : RealSpectrum (data g)) (D M A : ℝ) (q : Phase) :
    2*work ν A χ (wide n) (diskBlock H D M 1 n p) (diskBlock H D M 1 n q)
      (diskBlock H D M 3 n p) g ≤
    diskRate H C D M ν A χ n q * ‖p - diskPhase n q‖^2 +
      2*residualCost C ν χ * diskError D M n q g := by
  let x := diskBlock H D M 1 n p
  let y := diskBlock H D M 1 n q
  have hh := hd.work_bound hν hc.le (wide_pos hn) (block_real H D M n p)
    (block_real H D M n q) (block_real H D M n q) (block_poly_real H hn D M 3 p)
    hg (le_refl 0) (Or.inl rfl) A (wideD ρ D n)
  have he : loc (x-y) = p - diskPhase n q := by
    rw [loc_sub,block_loc,block_loc,hp.disk_eq]
  have hm := mul_le_mul_of_nonneg_left (mSq_le (wide n) (x-y))
    (growth_nn C A χ (wideD ρ D n) (wide n) y hν (le_refl 0))
  rw [he] at hm
  unfold x y at hm
  rw [block_residual H hn hc,block_residual H hn hc,block_keep H hn _ _ (by decide),
    sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at hh
  simp only [growth,powerSize,if_neg hc.ne',block_wick H hn] at hh hm
  unfold diskRate diskError
  linarith only [hh,hm,mul_nonneg hν.le (gradient_nn (wide n) (x-y)),
    mul_nonneg hc.le (quartic_nn (wide n) (x-y))]

end Kawasaki.Energy

