import Kawasaki.CutoffPowerBounds

/-! Cauchy–Schwarz for products of a positive power of an increment and any lower Wick power. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T M D s : ℝ} {p m r L : ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → C(Window T,Spectrum)}
variable {E V : Type} [NormedAddCommGroup E] [NormedAddCommGroup V]
  {F : Ω → E} {G : Ω → V} {q j J n : ℕ} {A B C t : ℝ}

theorem increment_product (hf : AllLp P F) (hg : AllLp P G)
    (hj : 0 < j) (hj' : j ≤ m) (hA : 0 ≤ A)
    (ht : 0 ≤ t) (ht' : t ≤ T) {x : ℝ} (hx : 1 ≤ x)
    (h₁ : (∫ w, ‖F w‖^(2*(j*(2*p))) ∂P) ≤ A*x^(10*(j*(2*p)))*t^(j*(2*p)))
    (h₂ : (∫ w, ‖G w‖^(2*(2*p)) ∂P) ≤ B) :
    (∫ w, (‖F w‖^j * ‖G w‖)^(2*p) ∂P) ≤
      (√A * √B * T^((j-1)*p))*x^((10*m)*p)*t^p := by
  have hx' := zero_le_one.trans hx
  have hT := ht.trans ht'
  apply (product_moment hf hg p j).trans
  refine (mul_le_mul (sqrt_le_sqrt h₁) (sqrt_le_sqrt h₂) (sqrt_nonneg _) (sqrt_nonneg _)).trans ?_
  rw [show 10*(j*(2*p)) = 10*j*p*2 by ring,show j*(2*p) = j*p*2 by ring,
    pow_mul x _ 2,pow_mul t _ 2,sqrt_mul (by positivity),sqrt_mul (by positivity),
    sqrt_sq (by positivity),sqrt_sq (by positivity)]
  have he : j*p = (j-1)*p+p := by rw [← Nat.succ_mul,show (j-1).succ = j by omega]
  rw [congrArg (fun n => t^n) he,pow_add]
  calc
    _ = (√A * √B * t^((j-1)*p))*x^((10*j)*p)*t^p := by ring
    _ ≤ _ := by gcongr; exact hx

end Kawasaki.Wick

