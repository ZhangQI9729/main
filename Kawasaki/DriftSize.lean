import Kawasaki.CanonicalPrep
import Kawasaki.ChemicalBound

/-! Critical Taylor expansion. All bounds below are pointwise in the
joint auxiliary state. An arbitrary fixed power of the size function
is harmless after multiplication by the amplitude. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}

def magnitudeAt (K : Kac (Grid N)) (δ : ℝ) (w : State N) := width N * rough K δ w

theorem rough_le (K : Kac (Grid N)) (δ : ℝ) (w : State N) :
    rough K δ w ≤ magnitudeAt K δ w :=
  le_mul_of_one_le_left (zero_le_one.trans (rough_one _ _ _)) (width_one _)

theorem size_one (K : Kac (Grid N)) (δ : ℝ) (w : State N) :
    1 ≤ magnitudeAt K δ w := (rough_one _ _ _).trans (rough_le _ _ _)

theorem size_width (K : Kac (Grid N)) (δ : ℝ) (w : State N) :
    width N ≤ magnitudeAt K δ w :=
  le_mul_of_one_le_right (zero_le_one.trans (width_one _)) (rough_one _ _ _)

theorem magnitude_cont (K : Kac (Grid N)) (δ : ℝ) : Continuous (magnitudeAt K δ) :=
  continuous_const.mul (cont_rough K δ)

def driftFactor (D r B : ℝ) := |r|/D+B
def shiftFactor (D r B : ℝ) := driftFactor D r B + (driftFactor D r B * B + 8)/slopeMin 5

theorem driftFactor_pos (hD : 0 < D) (hB : 0 < B) (r : ℝ) :
    0 < driftFactor D r B := by unfold driftFactor; positivity

theorem shiftFactor_pos (hD : 0 < D) (hB : 0 < B) (r : ℝ) :
    0 < shiftFactor D r B := by
  have := driftFactor_pos hD hB r
  have := slopeMin_pos 5
  unfold shiftFactor; positivity

namespace Critical
variable (a : Critical K β Q δ m c B D r C)
include a

theorem temp_diff (w : State N) :
    |β-1| ≤ driftFactor D r B * (δ*magnitudeAt K δ w)^2 := by
  have hD := a.hD
  have hB := a.hB
  have hu := one_le_pow₀ (size_one K δ w) (n := 2)
  have hw := (size_width K δ w).trans (le_self_pow₀ (size_one _ _ _) (by decide : (2:ℕ) ≠ 0))
  apply le_of_mul_le_mul_left _ a.hQ
  rw [← abs_of_pos a.hQ,← abs_mul,a.shift,abs_of_pos a.hQ]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hD,abs_of_nonneg a.nonneg,mul_pow,
    mul_left_comm Q,← mul_assoc Q,a.strength,driftFactor,add_mul]
  apply add_le_add
  · rw [← mul_assoc,div_mul_cancel₀ _ hD.ne']
    exact le_mul_of_one_le_right (abs_nonneg _) hu
  · rw [mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (a.bound.trans (mul_le_mul_of_nonneg_left hw hB.le)) hD.le

theorem target_bounds (hm : mag w.1 = m) (x : Grid N) :
    |K.field w.1 x| ≤ δ*magnitudeAt K δ w ∧
    |K.auxArgument β w.1 x| ≤ targetCost B * (δ*magnitudeAt K δ w) ∧
    |K.auxArgument β w.1 x - K.field w.1 x| ≤ shiftFactor D r B * (δ*magnitudeAt K δ w)^3 := by
  let u := δ*magnitudeAt K δ w
  have hd := a.hd
  have hB := a.hB
  have ht := driftFactor_pos a.hD hB r
  have he : δ*rough K δ w ≤ u := mul_le_mul_of_nonneg_left (rough_le _ _ _) hd.le
  have hf := (rough_field K hd w).trans he
  have hx := (K.maxField_ge w.1 x).trans hf
  have hs := (a.mean hm).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right hd.le (size_one K δ w)) hB.le)
  have hu : 0 ≤ u := (abs_nonneg _).trans hx
  refine ⟨hx,?_,?_⟩
  · apply (abs_add_le _ _).trans
    apply (add_le_add (K.field_beta_max β w.1 a.temp x)
      (K.chemical_linear β w.1 a.temp (a.spin hm))).trans
    exact (a.target hm).trans (mul_le_mul_of_nonneg_left he (targetCost_pos hB).le)
  · rw [Kac.auxArgument,show β*K.field w.1 x + K.chemical β w.1 - K.field w.1 x =
        (β-1)*K.field w.1 x + K.chemical β w.1 by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,shiftFactor,add_mul]
    apply add_le_add
    · exact (mul_le_mul (a.temp_diff w) hx (abs_nonneg _) (by change 0 ≤ _ * u^2; positivity)).trans_eq
        (by ring)
    · apply (K.chemical_cubic β w.1 a.temp (a.spin hm)).trans
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (slopeMin_pos 5).le
      apply le_trans (add_le_add (mul_le_mul (a.temp_diff w) hs (abs_nonneg _)
        (by change 0 ≤ _ * u^2; positivity)) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (K.maxField_nonneg _) hf 3) (by norm_num : (0:ℝ) ≤ 8)))
      exact le_of_eq (by unfold u; ring)

end Critical
end Kawasaki.Auxiliary
