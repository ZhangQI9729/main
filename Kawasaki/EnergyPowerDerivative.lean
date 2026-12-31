import Kawasaki.EnergyPowerPolynomial

/-! The Hermite derivative identity in the path-space Besov norm. -/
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
open Wick
variable {γ : ℝ} {u : ℝ} {R : ProductRule (1/2) roughOrder C}


theorem polynomial_linear_term {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (B : ℕ → E) :
    HasDerivAt (fun u : ℝ => ∑ i ∈ range (m+1+1), u^(m+1-i) • B i) (B m) 0 := by
  let c (i : ℕ) := ((m+1-i : ℕ) : ℝ) * (0:ℝ)^(m+1-i-1)
  have ht : HasDerivAt (fun u : ℝ => ∑ i ∈ range (m+1+1), u^(m+1-i) • B i)
      (∑ i ∈ range (m+1+1), c i • B i) 0 :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_pow (m+1-i) (0:ℝ)).smul_const (B i)
  have he : (∑ i ∈ range (m+1+1), c i • B i) = B m := by
    rw [sum_eq_single_of_mem m (mem_range.mpr (by omega))]
    · simp [c]
    intro i hi hne
    have h := mem_range.mp hi
    by_cases h' : i = m+1
    · simp [h',c]
    have hk : m+1-i-1 ≠ 0 := by omega
    simp [c,zero_pow hk]
  rw [he] at ht
  exact ht

def sharpDifferential (H : Cutoff ρ) (R : ProductRule (1/2) roughOrder C)
    (D : ℝ) (n : ℕ) (Z V : Trajectory T) (j : Fin 3) : Paths H T :=
  (j.val + 1) • factorPath H R 1 (projectedModes H (1/2) n V) (sharpOrder H D n Z j.val)

theorem sharpOrder_derivative (H : Cutoff ρ) (R : ProductRule (1/2) roughOrder C)
    (D : ℝ) (n : ℕ) (Z V : Trajectory T) (m : ℕ) :
    HasDerivAt (fun u : ℝ => sharpOrder H D n (Z + u • V) (m+1))
      ((m+1) • factorPath H R 1 (projectedModes H (1/2) n V) (sharpOrder H D n Z m)) 0 := by
  simp_rw [sharpOrder_polynomial H R]
  have ht := polynomial_linear_term m (shiftTerm H R D n Z V (m+1))
  have h : shiftTerm H R D n Z V (m+1) m =
      (m+1) • factorPath H R 1 (projectedModes H (1/2) n V) (sharpOrder H D n Z m) := by
    rw [shiftTerm,Nat.choose_succ_self_right,Nat.add_sub_cancel_left]
  rw [h] at ht
  exact ht

theorem three_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → Fin 3 → E) (v : Fin 3 → E) (h : ∀ j, HasDerivAt (fun u => f u j) (v j) 0) :
    HasDerivAt f v 0 :=
  hasDerivAt_pi.mpr h

theorem sharpPowers_derivative (H : Cutoff ρ) (R : ProductRule (1/2) roughOrder C)
    (D : ℝ) (n : ℕ) (Z V : Trajectory T) :
    HasDerivAt (fun u : ℝ => sharpPowers H D n (Z + u • V))
      (sharpDifferential H R D n Z V) 0 :=
  three_deriv (E := Paths H T) (fun u : ℝ => sharpPowers H D n (Z + u • V))
    (sharpDifferential H R D n Z V) fun j => sharpOrder_derivative H R D n Z V j.val

end Kawasaki.Energy

