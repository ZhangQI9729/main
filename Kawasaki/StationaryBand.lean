import Kawasaki.BandForcing

/-! Stationarity replaces the time integral of a singular operator
norm by the scalar damping estimate on each dyadic piece. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
open Refresh (hat hat_zero hat_add hat_scale hat_inv hat_sq hat_apply)
open scoped ComplexConjugate

def bandTest (K : Kac (Grid N)) (β Q δ : ℝ) (ρ : Plane → ℝ) (p j : ℕ) (w : State N) :=
  weightedBand ρ j w.2^(p-1) * weightedSlope K β Q δ ρ j w

theorem weighted_smooth (ρ : Plane → ℝ) (j N : ℕ) :
    ContDiff ℝ 1 (weightedBand (N := N) ρ j) :=
  contDiff_const.mul (bandSq_smooth ρ j N)

theorem bandTest_cont (K : Kac (Grid N)) (β Q δ : ℝ) (ρ : Plane → ℝ) (p j : ℕ) :
    Continuous (bandTest K β Q δ ρ p j) :=
  by
    unfold bandTest weightedSlope
    apply Continuous.mul
    · exact ((weighted_smooth ρ j N).continuous.comp continuous_snd).pow _
    · apply continuous_const.mul
      have ht := (bandWork_cont ρ j N).comp (continuous_snd.prodMk (velocity_cont K β 1 Q δ))
      exact ht

omit [IsProbabilityMeasure P] in
theorem Steady.band_test (h : Steady K β 1 Q δ m P) (hp : 0 < p)
    (ρ : Plane → ℝ) (j : ℕ) :
    (∫ w, bandTest K β Q δ ρ p j w ∂P) = 0 := by
  apply h.test (fun y => (p:ℝ)⁻¹ * (weightedBand ρ j y)^p) _
    (contDiff_const.mul ((weighted_smooth ρ j N).pow p)) (bandTest_cont _ _ _ _ _ _ _)
  intro σ y
  have he : HasDerivAt (fun t => weightedBand ρ j (direction y (velocity K β 1 Q δ σ y) t))
      (weightedSlope K β Q δ ρ j (σ,y)) 0 :=
    (band_deriv ρ j y _).const_mul _
  convert (he.pow p).const_mul (p:ℝ)⁻¹ using 1
  rw [direction_zero,bandTest]
  have hp' : (p:ℝ) ≠ 0 := by positivity
  dsimp
  field_simp

theorem band_absorb {X Y v : ℝ} (hp : 0 < p) (hr : 0 < R) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hv : v ≤ R*(Y-X)) :
    X^(p-1)*v + R/2*X^p ≤ R/2*(2*Y)^p := by
  have he := mul_le_mul_of_nonneg_left hv (pow_nonneg hx (p-1))
  rw [mul_sub,mul_sub,mul_left_comm _ R X,← pow_succ,Nat.sub_add_cancel hp] at he
  rcases le_total X (2*Y) with ht|ht
  · have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx ht (p-1))
      (mul_nonneg hr.le hy)
    have hrw : (2*Y)^p = 2*Y*(2*Y)^(p-1) := by rw [← pow_succ',Nat.sub_add_cancel hp]
    rw [hrw]
    linarith [mul_nonneg hr.le (pow_nonneg hx p)]
  · have hm := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ R*X^(p-1))
    have ht' : X^p = X^(p-1)*X := by rw [← pow_succ,Nat.sub_add_cancel hp]
    rw [ht'] at he ⊢
    linarith [mul_nonneg hr.le (pow_nonneg (show 0 ≤ 2*Y by positivity) p)]

end Kawasaki.Auxiliary
