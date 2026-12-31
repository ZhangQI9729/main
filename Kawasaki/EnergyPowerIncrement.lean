import Kawasaki.EnergyPowerFactor

/-! A local bound on arbitrary finite difference quotients, uniform in the Fourier radius. -/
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


theorem polynomial_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (b : ℕ → E) (u : ℝ) :
    (∑ i ∈ range (m+1), u^(m-i) • b i) - b m = ∑ i ∈ range m, u^(m-i) • b i := by
  rw [sum_range_succ,tsub_self,pow_zero,one_smul,add_sub_cancel_right]

theorem polynomial_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (b : ℕ → E) (c : ℕ → ℝ) (hu : |u| ≤ 1) (hb : ∀ i < m, ‖b i‖ ≤ c i) :
    ‖∑ i ∈ range m, u^(m-i) • b i‖ ≤ |u| * ∑ i ∈ range m, c i := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  have hi' := mem_range.mp hi
  rw [norm_smul,Real.norm_eq_abs,abs_pow]
  exact mul_le_mul (pow_le_of_le_one (abs_nonneg _) hu (by omega))
    (hb i hi') (norm_nonneg _) (abs_nonneg _)

theorem sharpOrder_increment (H : Cutoff ρ) (R : ProductRule (1/2) roughOrder C)
    (D : ℝ) (n : ℕ) (Z V : Trajectory T) (m : ℕ) (u : ℝ) :
    sharpOrder H D n (Z + u • V) m - sharpOrder H D n Z m =
      ∑ i ∈ range m, u^(m-i) • shiftTerm H R D n Z V m i := by
  have he : shiftTerm H R D n Z V m m = sharpOrder H D n Z m := by
    rw [shiftTerm,tsub_self,Nat.choose_self,one_smul]
    ext1 t
    rfl
  rw [sharpOrder_polynomial H R,← he]
  exact polynomial_increment m (shiftTerm H R D n Z V m) u

theorem shiftTerm_bound (R : ProductRule (1/2) roughOrder C)
    (hz : ‖sharpPowers H D n Z‖ ≤ B) (hv : ‖projectedModes H (1/2) n V‖ ≤ L) (hi : j ≤ 3) :
    ‖shiftTerm H R D n Z V m j‖ ≤ changeConstant H C m j * L^(m-j) * powerCeiling H B := by
  have := H.smoothC_pos
  have := R.pos
  have := powerCeiling_nonneg H B
  have := (norm_nonneg (projectedModes H (1/2) n V)).trans hv
  rw [shiftTerm,changeConstant]
  refine le_trans (norm_nsmul_le (a := factorPath H R (m-j) (projectedModes H (1/2) n V)
    (sharpOrder H D n Z j)) (n := m.choose j)) ?_
  apply (mul_le_mul_of_nonneg_left (pathFactor_bound H R _ _ _) (Nat.cast_nonneg _)).trans
  rw [mul_assoc (m.choose j : ℝ),mul_assoc (m.choose j : ℝ)]
  gcongr
  exact sharpOrder_bound hz hi

def orderCost (H : Cutoff ρ) (C B L : ℝ) (m : ℕ) :=
  ∑ i ∈ range m, changeConstant H C m i * L^(m-i) * powerCeiling H B

theorem order_increment_bound (R : ProductRule (1/2) roughOrder C)
    (hz : ‖sharpPowers H D n Z‖ ≤ B) (hv : ‖projectedModes H (1/2) n V‖ ≤ L)
    (hm : m ≤ 3) (hu : |u| ≤ 1) :
    ‖sharpOrder H D n (Z + u • V) m - sharpOrder H D n Z m‖ ≤
      |u| * orderCost H C B L m := by
  rw [sharpOrder_increment H R,orderCost]
  exact polynomial_bound m (shiftTerm H R D n Z V m)
    (fun i => changeConstant H C m i * L^(m-i) * powerCeiling H B)
    hu fun i hi => shiftTerm_bound R hz hv (by omega : i ≤ 3)

end Kawasaki.Energy

