import Kawasaki.AmplitudeLoss

/-! The drift before centering and the exact remainder in e:renaux.
The chemical potential is a constant in space, so it disappears when
testing against a centered function. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}

def polynomialForce (D r C : ℝ) (x : ℝ) := r*x - D/3 * H 3 x C

def residual (K : Kac (Grid N)) (β Q δ D r C : ℝ) (σ : Config (Grid N)) (x : Grid N) :=
  force K β 1 Q δ σ x - Q/δ * K.chemical β σ -
    polynomialForce D r C (K.rescaled δ σ x)

def residualCost (D r B : ℝ) :=
  4*rateCost + D * (2*targetCost B^5 + shiftFactor D r B * targetCost B^2)

def forceCost (D r B : ℝ) := 4*rateCost + D*(targetCost B^3 + shiftFactor D r B)

theorem residualCost_pos (hD : 0 < D) (hB : 0 < B) (r : ℝ) : 0 < residualCost D r B := by
  have := targetCost_pos hB
  have := shiftFactor_pos hD hB r
  have := rateCost_pos
  unfold residualCost; positivity

theorem forceCost_pos (hD : 0 < D) (hB : 0 < B) (r : ℝ) : 0 < forceCost D r B := by
  have := targetCost_pos hB
  have := shiftFactor_pos hD hB r
  have := rateCost_pos
  unfold forceCost; positivity

namespace Critical
variable (a : Critical K β Q δ m c B D r C)
include a

theorem residual_eq (σ : Config (Grid N)) (x : Grid N) :
    residual K β Q δ D r C σ x = Q/δ*K.auxError β σ x + Q/δ *
      (tanh (K.auxArgument β σ x) - K.auxArgument β σ x + K.field σ x^3/3) := by
  have hd := a.hd
  have hm := a.shift
  rw [← a.strength] at hm
  rw [residual,polynomialForce,H_three,force,Refresh.field,Kac.auxTarget,
    Kac.auxArgument,Kac.rescaled,← a.strength]
  rw [show r = Q*(β-1)-Q*δ^2*C by linarith]
  field_simp
  ring

theorem residual_bound (hm : mag w.1 = m) (x : Grid N) :
    |residual K β Q δ D r C w.1 x| ≤ residualCost D r B * (δ*magnitudeAt K δ w^5) := by
  obtain ⟨hx,hz,he⟩ := a.target_bounds hm x
  have hd := a.hd
  have hB := a.hB
  have hD := a.hD
  have hu := size_one K δ w
  have hv := zero_lt_one.trans_le hu
  have hc : 1 ≤ targetCost B := by
    unfold targetCost
    linarith [div_pos (show 0 < B + 2 by positivity) (slopeMin_pos 5)]
  have ht := tanh_cost hz (hx.trans (le_mul_of_one_le_left (by positivity) hc)) he
  rw [a.residual_eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul (Q/δ) (tanh _ - _ + _),abs_of_pos (div_pos a.hQ hd),residualCost,add_mul]
  apply add_le_add
  · apply (size_error a hm _).trans
    have := rateCost_pos
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu)
  · apply (mul_le_mul_of_nonneg_left ht (div_pos a.hQ hd).le).trans
    let L := 2*targetCost B^5 + shiftFactor D r B * targetCost B^2
    have hL : 0 < L := by
      have := targetCost_pos hB
      have := shiftFactor_pos hD hB r
      unfold L; positivity
    change Q/δ * (L * (δ*magnitudeAt K δ w)^5) ≤ D*L*_
    rw [show Q/δ * (L * (δ*magnitudeAt K δ w)^5) =
        (Q*δ^2)*L*(δ*magnitudeAt K δ w^5)*δ by field_simp,a.strength]
    exact mul_le_of_le_one_right (by positivity) a.unit

theorem force_bound (hm : mag w.1 = m) (x : Grid N) :
    |force K β 1 Q δ w.1 x| ≤ forceCost D r B * magnitudeAt K δ w^3 := by
  obtain ⟨_,hz,he⟩ := a.target_bounds hm x
  have hd := a.hd
  have hu := size_one K δ w
  have ht := (abs_sub_le (tanh (K.auxArgument β w.1 x))
    (K.auxArgument β w.1 x) (K.field w.1 x)).trans
    (add_le_add ((tanh_cubic _).trans (pow_le_pow_left₀ (abs_nonneg _) hz 3)) he)
  rw [force,one_mul,Refresh.field,sub_sub_sub_cancel_right,mul_add,add_comm]
  apply (abs_add_le _ _).trans
  rw [abs_mul (Q/δ) (K.auxTarget _ _ _ - _),abs_of_pos (div_pos a.hQ hd),forceCost,add_mul]
  apply add_le_add
  · exact (a.error hm _).trans (le_mul_of_one_le_right
      (mul_nonneg (by norm_num) rateCost_pos.le) (one_le_pow₀ hu))
  · apply (mul_le_mul_of_nonneg_left ht (div_pos a.hQ hd).le).trans
    rw [← a.strength]
    exact le_of_eq (by field_simp)

end Critical
end Kawasaki.Auxiliary
