import Kawasaki.EnergyDissipative

/-! Finite-level error in the coercive estimate. The noise bound need only hold on the higher grid. -/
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

def shiftCost (ht : 0 ≤ T) (K L ν χ D M : ℝ) (W : Fin 3 → Paths H T) (m n : ℕ)
    (X Z : Trajectory T) (t : ℝ) :=
  L + K * massTail X m + dissipDiff ht ρ ν m n X t +
    χ*fourthGap ρ m n (unfoldPath ht X t) + shiftGap ht D M χ W m n X Z X t

theorem shiftCost_nn (ht : 0 ≤ T) (hk : 0 ≤ K) (hl : 0 ≤ L) (hn : 0 < ν) (hc : 0 ≤ χ)
    (D M : ℝ) (W : Fin 3 → Paths H T) (hm : 0 < m) (h : 2*m ≤ n)
    (X Z : Trajectory T) (t : ℝ) :
    0 ≤ shiftCost ht K L ν χ D M W m n X Z t :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg hl (mul_nonneg hk (norm_nonneg _)))
    (mul_nonneg hn.le (sub_nonneg.mpr (grad_nested H hm h _))))
    (mul_nonneg hc (fourthGap_nn _ _ _ _))) (shiftGap_nn _ _ _ hc _ _ _ _ _ _ _)

theorem EnhancedEquation.cost_int (hx : EnhancedEquation ht M ν A χ p Z W X)
    (K L D : ℝ) (m n : ℕ) :
    Integrable (shiftCost ht K L ν χ D M W m n X Z) (timeLaw T) :=
  (((integrable_const _).add (dissip_int ht ρ ν m n X)).add ((time_int
    ((fourthGap_cont ρ m n).comp (unfold_cont ht X)) T).const_mul χ)).add
      (hx.shiftGap_int D m n X)

theorem EnhancedEquation.cost_eq (hx : EnhancedEquation ht M ν A χ p Z W X)
    (K L D : ℝ) (m n : ℕ) :
    accum (shiftCost ht K L ν χ D M W m n X Z) T =
    T*(L+K*massTail X m) + accum (dissipDiff ht ρ ν m n X) T +
    χ*(∫ t, fourthGap ρ m n (unfoldPath ht X t) ∂timeLaw T) +
    accum (shiftGap ht D M χ W m n X Z X) T := by
  have hu : Integrable (fun _ => L + K*massTail X m) (timeLaw T) := integrable_const _
  have hv := dissip_int ht ρ ν m n X
  have hw := (time_int ((fourthGap_cont ρ m n).comp (unfold_cont ht X)) T).const_mul χ
  unfold accum shiftCost
  erw [integral_add ((hu.add hv).add hw) (hx.shiftGap_int D m n X)]
  simp only [Pi.add_apply]
  erw [integral_add (hu.add hv) hw]
  simp only [Pi.add_apply]
  rw [integral_add hu hv,integral_const_mul,time_const ht]; rfl

end Kawasaki.Energy

