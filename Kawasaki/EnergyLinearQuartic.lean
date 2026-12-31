import Kawasaki.EnergySolution

/-! A uniform fourth power estimate for rough paths with bounded projected gradient energy. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {N : ℕ} {f g v w z u r x y : Grid N → ℝ} {C D F R Z : ℝ} {B P U G L E : ℝ}
open Auxiliary (cx gn)



theorem Dual.fourth_power (h : Dual ρ C) (hN : 16 ≤ N)
    (hi : 0 ≤ D) (hint : two w ^ 4 ≤ D * one w ^ 2) :
    two (w*w)^2 ≤ one w^2 + penalty (threshold C 1 1) (size ρ w) 0 0 * D := by
  obtain ⟨P,hP,hp,hz,_,_⟩ := scale_exists (threshold_ge h.pos zero_lt_one zero_le_one)
    (size ρ w) 0 (le_refl 0)
  obtain ⟨E,hE,hw,he,he'⟩ := budget hP hi hint w
  have ha := charge zero_lt_one zero_le_one h.pos (zero_lt_one.trans_le hP)
    (size_nonneg _ _) hz (h.third hN w hP hw he he' (Or.inl rfl))
  have hd : dot (w*w*w) w = two (w*w)^2 := by
    rw [two_sq]
    simp only [dot,gridPair,Pi.mul_apply,mul_assoc]
  rw [hd,abs_of_nonneg (sq_nonneg _),hE,fraction] at ha
  rw [← hp]
  linarith [sq_nonneg (two (w*w))]

end Kawasaki.Energy

