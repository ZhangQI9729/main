import Kawasaki.EnergySqrtLimit

/-! Uniform integral bound for the Gronwall coefficient of a pair. -/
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

def gammaPath (ht : 0 ≤ T) (ρ : Plane → ℝ) (n : ℕ) (X Y : Trajectory T) (s : ℝ) :=
  gamma ρ n (unfoldPath ht X s) (unfoldPath ht Y s)

theorem gamma_cont (ht : 0 ≤ T) (ρ : Plane → ℝ) (n : ℕ) (X Y : Trajectory T) :
    Continuous (gammaPath ht ρ n X Y) :=
  continuous_const.mul (((gradAt_cont ρ n).comp (unfold_cont ht X)).add
    ((gradAt_cont ρ n).comp (unfold_cont ht Y)))

def pairRate (ht : 0 ≤ T) (C ν A χ D : ℝ) (n : ℕ) (P : ℝ → Rough H) (X Y : Trajectory T)
    (s : ℝ) :=
  2*amp C ν A χ D n P (gammaPath ht ρ n X Y) s

theorem rate_pos_pair (ht : 0 ≤ T) (C A χ D : ℝ) (hn : 0 < ν) (n : ℕ) (P : ℝ → Rough H)
    (X Y : Trajectory T) (s : ℝ) : 0 ≤ pairRate ht C ν A χ D n P X Y s :=
  mul_nonneg (by norm_num) (amp_nn _ _ _ _ hn _ _ (fun _ => gamma_nn _ _ _ _) _)

theorem pairRate_int (ht : 0 ≤ T) (C ν A χ D : ℝ) (n : ℕ) (hp : Continuous P)
    (X Y : Trajectory T) : Integrable (pairRate ht C ν A χ D n P X Y) (timeLaw T) :=
  (amp_int _ _ _ _ _ _ hp (gamma_cont _ _ _ _ _) T).const_mul _

theorem Spends.pair_bound (hx : Spends ht ρ ν χ X B) (hy : Spends ht ρ ν χ Y B')
    (hn : 0 < ν) (hc : 0 ≤ χ) (h : Continuous P) (hJ : 0 < J)
    (hk : accum (fun t => baseRate C ν A χ D J (P t)) T ≤ K) :
    accum (pairRate ht C ν A χ D J P X Y) T ≤
      2*(K + multCost C ν χ * (4*(B/ν+B'/ν))) := by
  rw [show accum (pairRate ht C ν A χ D J P X Y) T =
    2*accum (amp C ν A χ D J P (gammaPath ht ρ J X Y)) T from integral_const_mul _ _,
    amp_accum _ _ _ _ _ _ h (gamma_cont _ _ _ _ _)]
  apply mul_le_mul_of_nonneg_left (add_le_add hk
    (mul_le_mul_of_nonneg_left _ (multCost_nn _ _ hn))) (by norm_num)
  unfold accum gammaPath gamma
  rw [integral_const_mul]
  erw [integral_add (time_int ((gradAt_cont ρ J).comp (unfold_cont ht X)) T)
    (time_int ((gradAt_cont ρ J).comp (unfold_cont ht Y)) T)]
  exact mul_le_mul_of_nonneg_left (add_le_add (hx.grad_bound hn hc hJ)
    (hy.grad_bound hn hc hJ)) (by norm_num)

end Kawasaki.Energy

