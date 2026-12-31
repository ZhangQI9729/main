import Kawasaki.FreeComparison
import Kawasaki.DyadicCauchy

/-! The logarithmic mass at a dyadic quadrature scale is bounded
linearly in the scale index. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

def ceilingCost (V : ℝ) := 1 + V * (8*34)
def sizeAt (n : ℕ) := 16 * 2^n

theorem ceiling_pos (hv : 0 < V) : 0 < ceilingCost V := by unfold ceilingCost; positivity

theorem mass_dyadic (hv : 0 < V) (n : ℕ) :
    massCost V (sizeAt n) ≤ ceilingCost V * ((n:ℝ)+1) := by
  have hn : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hb : 2*(sizeAt n:ℝ)+1 ≤ 33 * (2:ℝ)^n := by
    unfold sizeAt
    push_cast; linarith
  have hp : 1 ≤ 2*(sizeAt n:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have hh := Real.log_le_log (zero_lt_one.trans_le hp) hb
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
  have hh' : 1+|log (mesh (sizeAt n))| ≤ 34*((n:ℝ)+1) := by
    rw [mesh,log_inv,abs_neg,abs_of_nonneg (Real.log_nonneg hp)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (33:ℝ)),
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)))
        (Nat.cast_nonneg (α := ℝ) n),Nat.cast_nonneg (α := ℝ) n]
  unfold massCost ceilingCost
  rw [add_mul,one_mul,mul_assoc V,mul_assoc (8:ℝ)]
  gcongr
  exact le_add_of_nonneg_left (by positivity)

theorem change_dyadic (V : ℝ) (n : ℕ) :
    changeCost V (2^n) = V*((4:ℝ)⁻¹)^n := by
  unfold changeCost
  push_cast
  rw [← pow_mul,Nat.mul_comm,pow_mul,inv_pow]
  norm_num

theorem window_cost (hv : 0 < V) (M : ℝ) (m p n : ℕ) :
    pointCost M m p (massCost V (sizeAt n)) (changeCost V (2^n)) ≤
      pointCost M m p (ceilingCost V) V * ((n:ℝ)+1)^(2*(2*p)) * ((4:ℝ)⁻¹)^n := by
  have hl := zero_le_one.trans (mass_ge hv (sizeAt n))
  have hC := ceiling_pos hv
  have ht : 0 ≤ translationCost m M := sq_nonneg _
  apply le_trans (b := pointCost M m p (ceilingCost V*((n:ℝ)+1)) (V*((4:ℝ)⁻¹)^n))
  · rw [change_dyadic]
    unfold pointCost loss
    gcongr
    exact mass_dyadic hv n
  apply le_of_eq
  unfold pointCost loss
  rw [show 2*(2*p) = 4*p by omega,pow_mul]
  simp only [mul_pow]
  ring

end Chaos
end Kawasaki
