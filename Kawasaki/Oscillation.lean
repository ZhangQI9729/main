import Kawasaki.SampledScale
import Kawasaki.TanhGap

/-! Critical remainder. A pairwise comparison controls oscillation
without differentiating a maximum over the lattice. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
variable {B D r : ℝ}
variable {b : ℝ} {u v : Grid N}

def threshold (D r B : ℝ) := 1 + 1000*(|r|/D+B) + 2048*rateCost/D

theorem threshold_bounds (hD : 0 < D) (hB : 0 < B) (r : ℝ) :
    1 ≤ threshold D r B ∧ 1000*(|r|/D+B) ≤ threshold D r B ∧
    2048*rateCost/D ≤ threshold D r B := by
  have := rateCost_pos
  have he : 0 ≤ |r|/D+B := by positivity
  have hf : 0 ≤ 2048*rateCost/D := by positivity
  unfold threshold
  constructor
  · linarith
  · constructor <;> linarith

theorem Critical.loss (h : Critical K β Q δ m c B D r C)
    (hb : threshold D r B*width N ≤ b) :
    1 ≤ b ∧ β-1 ≤ (δ*b)^2/1000 ∧ 8*rateCost ≤ D*b^3/256 := by
  have he := threshold_bounds h.hD h.hB r
  have hw := width_one N
  have ht := (le_mul_of_one_le_right (zero_le_one.trans he.1) hw).trans hb
  have hb1 := he.1.trans ht
  refine ⟨hb1,?_,?_⟩
  · have hr : |r|/D + C ≤ (|r|/D + B)*width N := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right (div_nonneg (abs_nonneg _) h.hD.le) hw) h.bound
    have hl := (mul_le_mul_of_nonneg_right he.2.1 (zero_le_one.trans hw)).trans hb
    have hs : r/D + C ≤ b^2/1000 := by
      linarith [div_le_div_of_nonneg_right (le_abs_self r) h.hD.le, one_le_pow₀ hb1 (n := 2),
        le_self_pow₀ hb1 (by decide : (2:ℕ) ≠ 0)]
    have hu := mul_le_mul_of_nonneg_left hs h.hD.le
    rw [mul_add,mul_div_cancel₀ _ h.hD.ne'] at hu
    apply le_of_mul_le_mul_left _ h.hQ
    rw [h.shift,mul_pow,← mul_div_assoc,← mul_assoc,h.strength]
    exact hu.trans_eq (by ring)
  · have hl := (div_le_iff₀ h.hD).mp ((he.2.2.trans ht).trans
      (le_self_pow₀ hb1 (by decide : (3:ℕ) ≠ 0)))
    linarith

theorem apply_oscillation (K : Kac (Grid N)) (h : ∀ i j, f i - f j ≤ b)
    (x y : Grid N) : K.apply f x - K.apply f y ≤ b := by
  have hh (i : Grid N) : f i ≤ b + K.apply f y := by
    have he := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (show f i ≤ b + f j by linarith [h i j]) (K.nonneg y j)
    simp only [mul_add,sum_add_distrib,← sum_mul,K.mass,_root_.one_mul] at he
    exact he
  have he := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hh i) (K.nonneg x i)
  rw [← sum_mul,K.mass,_root_.one_mul] at he
  exact sub_le_iff_le_add.mpr he

theorem fluct_difference (K : Kac (Grid N)) (hd : 0 < δ) (σ : Config (Grid N))
    (y : Grid N → ℝ) (i j : Grid N) :
    K.field σ i - K.field σ j =
      δ*(y i - y j) + δ*(fluct K δ σ y i - fluct K δ σ y j) := by
  unfold fluct field
  field_simp
  ring

theorem fluct_small (hd : 0 < δ) (hs : 16*‖z‖ ≤ b) (i j : Grid N) :
    |δ*(z i-z j)| ≤ δ*b/8 := by
  rw [abs_mul,abs_of_pos hd,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hd.le
  apply (abs_sub _ _).trans
  simp only [← Real.norm_eq_abs]
  linarith [norm_le_pi_norm z i,norm_le_pi_norm z j]

theorem contact_cap (hd : 0 < δ) (hs : 16*‖fluct K δ σ y‖ ≤ b)
    (hu : y u-y v = b) : δ*b ≤ 4 := by
  have he := fluct_difference K hd σ y u v
  rw [hu] at he
  linarith [(abs_le.mp (fluct_small hd hs u v)).1,(abs_le.mp (K.field_bound σ u)).2,
    (abs_le.mp (K.field_bound σ v)).1]

end Kawasaki.Auxiliary
