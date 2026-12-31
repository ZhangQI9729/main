import Kawasaki.EnergyDual

/-! Choice of interpolation scale. Only the sixteenth moment of the
first field and the eighth moment of the Wick square enter the coefficient. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {N : ℕ} {f g v w z u r x y : Grid N → ℝ} {C D F R Z : ℝ} {B P U G L E : ℝ}
open Auxiliary (cx gn)

def penalty (K Z U G : ℝ) := K^16*(1+Z^16+U^8+G)

theorem penalty_nn {K : ℝ} (Z U : ℝ) (hG : 0 ≤ G) : 0 ≤ penalty K Z U G := by
  unfold penalty; positivity

theorem scale_exists {K : ℝ} (hK : 1 ≤ K) (Z U : ℝ) (hG : 0 ≤ G) :
    ∃ P : ℝ, 1 ≤ P ∧ P^16 = penalty K Z U G ∧ K*Z ≤ P ∧ K*U ≤ P^2 ∧ G ≤ P^16 := by
  let P := penalty K Z U G ^ ((1:ℝ)/16)
  have hk : 0 < K := zero_lt_one.trans_le hK
  have he : 1+Z^16+U^8+G ≤ penalty K Z U G :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hK)
  have h : 1 ≤ penalty K Z U G := by linarith [show 0 ≤ Z^16 by positivity,show 0 ≤ U^8 by positivity]
  have hp : 1 ≤ P := one_le_rpow h (by norm_num)
  have ht : P^16 = penalty K Z U G := by
    unfold P
    rw [← Real.rpow_mul_natCast (penalty_nn Z U hG)]
    norm_num
  refine ⟨P,hp,ht,?_,?_,by rw [ht]; exact (le_add_of_nonneg_left (by positivity)).trans he⟩
  · apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (zero_le_one.trans hp)
    rw [mul_pow,ht,penalty]
    exact mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ U^8 by positivity]) (by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (sq_nonneg _)
  rw [mul_pow,← pow_mul,show 2*8 = 16 from rfl,ht,penalty]
  exact mul_le_mul (pow_le_pow_right₀ hK (by decide))
    (by linarith [show 0 ≤ Z^16 by positivity]) (by positivity) (by positivity)

theorem budget (hP : 1 ≤ P) (hi : 0 ≤ D) (hint : two w ^ 4 ≤ D * one w ^ 2)
    (v : Grid N → ℝ) : ∃ E, E^2 = one w^2 + two (v*w)^2 + P^16*D ∧
      one w ≤ E ∧ two w*P^4 ≤ E ∧ two (v*w) ≤ E := by
  let F := one w^2 + two (v*w)^2 + P^16*D
  have hf : 0 ≤ F := by unfold F; positivity
  have hp := zero_le_one.trans hP
  have hu : 0 ≤ P^16*D := by positivity
  refine ⟨√F,sq_sqrt hf,?_,?_,?_⟩
  · exact le_sqrt_of_sq_le (by unfold F; nlinarith [sq_nonneg (two (v*w))])
  · apply le_sqrt_of_sq_le
    apply le_of_sq_le_sq _ hf
    rw [← pow_mul,show 2*2 = 4 from rfl,mul_pow,← pow_mul,show 4*4 = 16 from rfl]
    apply (mul_le_mul_of_nonneg_right hint (by positivity : 0 ≤ P^16)).trans
    rw [show D*one w^2*P^16 = (P^16*D)*one w^2 by ring,sq F]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity))
      (by unfold F; nlinarith [sq_nonneg (two (v*w))]) (sq_nonneg _) hf
  · exact le_sqrt_of_sq_le (by unfold F; nlinarith [sq_nonneg (one w)])

def threshold (C ν χ : ℝ) := 1+384*C*(ν+χ)/ν
def fraction (ν χ : ℝ) := ν*χ/(64*(ν+χ))

theorem threshold_ge (hC : 0 < C) (hn : 0 < ν) (hc : 0 ≤ χ) : 1 ≤ threshold C ν χ :=
  le_add_of_nonneg_right (by positivity)

theorem fraction_bounds (hC : 0 < C) (hn : 0 < ν) (hc : 0 ≤ χ) :
    0 ≤ fraction ν χ ∧ fraction ν χ ≤ ν/16 ∧ fraction ν χ ≤ χ/4 ∧
    6*χ*C ≤ fraction ν χ * threshold C ν χ := by
  have : 0 ≤ fraction ν χ := by unfold fraction; positivity
  refine ⟨this,?_,?_,?_⟩
  · unfold fraction; field_simp; nlinarith
  · unfold fraction; field_simp; nlinarith
  · rw [threshold,mul_add,mul_one,show fraction ν χ * (384*C*(ν+χ)/ν) = 6*χ*C by
      unfold fraction; field_simp; ring]
    exact le_add_of_nonneg_left this

end Kawasaki.Energy

