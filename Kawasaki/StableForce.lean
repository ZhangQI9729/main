import Kawasaki.RatioPeak
import Kawasaki.RateDefect

/-! The nonlinear forcing with the full linear temperature removed.
The loss at each frequency is summable at logarithmic cost. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)} {Y : ℝ → Ω → Grid N → ℝ}
    {hm : |m| ≤ (Fintype.card (Grid N) : ℤ)}
    {hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]} {hQ : 0 ≤ Q}
variable {B A d b M ζ ρ a : ℝ} {p : ℕ}
    (h : Chain (K.auxStationary β hQ m hm hp) μ X)
    (k : Scale K β θ Q δ m c B)

def reserve (B : ℝ) := 1+B+B/slopeMin 1

theorem reserve_one (hB : 0 < B) : 1 ≤ reserve B := by
  have := slopeMin_pos 1
  unfold reserve
  linarith [div_nonneg hB.le this.le]

def driveCost (B : ℝ) := 2*(9*reserve B)^3+4*rateCost

theorem driveCost_pos (hB : 0 < B) : 0 < driveCost B := by
  have := zero_lt_one.trans_le (reserve_one hB)
  have := rateCost_pos
  unfold driveCost; positivity

def driveScale (Q δ : ℝ) := Q*δ^2+δ

theorem Scale.driveScale_pos (a : Scale K β θ Q δ m c B) : 0 < driveScale Q δ :=
  add_pos (mul_pos a.hQ (sq_pos_of_pos a.hd)) a.hd

include k in
theorem local_force (he : mag σ = m) (hv : 1 ≤ V) (hr : K.fieldRatio δ σ ≤ V)
    (x : Grid N) :
    |force K β β Q δ σ x| ≤ driveCost B * driveScale Q δ * V^3 := by
  have hd := k.hd
  have hq := k.hQ
  have hB := k.hB
  have hV := zero_lt_one.trans_le hv
  have h₁ := le_mul_of_one_le_right (zero_le_one.trans (reserve_one hB)) hv
  have h₂ := (reserve_one hB).trans h₁
  have hm' := k.mean he
  have hs := k.spin he
  have ht : atanh |spinMean σ| ≤ δ*(reserve B*V) := by
    apply (atanh_le hs).trans
    apply (div_le_div_of_nonneg_right hm' (slopeMin_pos _).le).trans
    rw [mul_comm B,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hd.le
    exact le_trans (by unfold reserve; linarith : B/slopeMin 1 ≤ reserve B) h₁
  have hz (x) : |field K σ x| ≤ δ*(reserve B*V) := by
    have hx := K.maxField_ge σ x
    have hu : K.maxField σ ≤ V*δ := (div_le_iff₀ hd).mp (by unfold Kac.fieldRatio at hr; linarith)
    apply (abs_sub _ _).trans
    apply (add_le_add (hx.trans hu) hm').trans
    rw [← add_mul,mul_comm δ]
    apply mul_le_mul_of_nonneg_right _ hd.le
    have := slopeMin_pos 1
    unfold reserve
    nlinarith [mul_nonneg (div_nonneg hB.le this.le) hV.le]
  have hb := forcing_le (K := K) hd h₂ k.temp hs ht hz
    (y := 0) (fun _ => by simpa using hd.le) (by simpa using field_center K σ) x
  have he' : drive (spinMean σ) β (field K σ) x = K.auxTarget β σ x - spinMean σ :=
    centered_field K σ (by linarith) β x
  simp only [forcing,add_zero,he'] at hb
  rw [force,abs_mul,abs_of_pos (div_pos hq hd)]
  apply (mul_le_mul_of_nonneg_left hb (div_pos hq hd).le).trans
  have e : Q/δ*(4*rateCost/Fintype.card (Grid N)) = 4*rateCost*δ := by
    rw [k.hq]; field_simp
  rw [cost,mul_add,e,driveCost,add_mul,add_mul]
  apply add_le_add
  · have hl : Q*δ^2 ≤ driveScale Q δ := le_add_of_nonneg_right hd.le
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (by have := zero_lt_one.trans_le (reserve_one hB); positivity))
      (pow_nonneg hV.le 3))
    exact le_of_eq (by field_simp)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hq.le (sq_nonneg δ)))
    (mul_nonneg (by norm_num : (0:ℝ)≤4) rateCost_pos.le)).trans
    (le_mul_of_one_le_right (mul_nonneg (by have := rateCost_pos; positivity)
      k.driveScale_pos.le) (one_le_pow₀ hv))

include k in
theorem component_gain (he : mag σ = m) (hv : 1 ≤ V) (hr : K.fieldRatio δ σ ≤ V)
    (j : Directions N) :
    |component K β β Q δ j σ| ≤ |K.symbol (index N j.1.val)| * 
      (driveCost B*driveScale Q δ*V^3) := by
  have ht := hat_bound (local_force k he hv hr) j.1.val
  have hl : ‖hat (K.apply (force K β β Q δ σ)) j.1.val‖ ≤
      |K.symbol (index N j.1.val)| * (driveCost B*driveScale Q δ*V^3) := by
    rw [hat_apply k.invariant,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  unfold component expandGrid
  split
  · exact (Complex.abs_re_le_norm _).trans hl
  exact (Complex.abs_im_le_norm _).trans hl

end Kawasaki.Auxiliary
