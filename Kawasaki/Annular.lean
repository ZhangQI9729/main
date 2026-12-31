import Kawasaki.Residual
import Kawasaki.Tanh

/-! §5, l:ann. Variation under a single exchange for an arbitrary averaging kernel. -/
open Finset Real
noncomputable section
namespace Kawasaki

theorem quotient_change (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    |a/b - c/d| ≤ (|a-c| + |c/d| * |d-b|) / b := by
  rw [le_div_iff₀ hb, ← abs_of_pos hb, ← abs_mul]
  rw [abs_of_pos hb, show (a/b - c/d)*b = a-c + c/d*(d-b) by field_simp; ring]
  exact (abs_add_le _ _).trans (by rw [abs_mul])

namespace Kac
variable {I : Type*} [Fintype I] (k : Kac I) (β : ℝ)

theorem field_L1 (σ τ : Config I) :
    ∑ x, |k.field τ x - k.field σ x| ≤ variation σ τ := by
  have hu : (∑ x, ∑ i, k.K x i * |spin τ i - spin σ i|) = variation σ τ := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [k.symm _ i, ← sum_mul, k.mass, one_mul]
  rw [← hu]
  refine sum_le_sum fun x _ => ?_
  unfold field apply
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (k.nonneg _ _)]

theorem therm_diff (σ τ : Config I) (x : I) :
    |k.therm β τ x - k.therm β σ x| ≤ |β| * |k.field τ x - k.field σ x| := by
  unfold therm
  refine (tanh_lip _ _).trans ?_
  rw [← mul_sub, abs_mul]

theorem therm_L1 (σ τ : Config I) :
    ∑ x, |k.therm β τ x - k.therm β σ x| ≤ |β| * variation σ τ := by
  refine (sum_le_sum fun x _ => k.therm_diff β σ τ x).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (k.field_L1 σ τ) (abs_nonneg _)

theorem residual_L1 (σ τ : Config I) :
    (∑ x, |k.eta β τ x - k.eta β σ x|) ≤ (1 + |β|) * variation σ τ ∧
    (∑ x, |k.damp β τ x - k.damp β σ x|) ≤ (1 + |β|) * variation σ τ := by
  have h : (∑ x, (|spin τ x - spin σ x| + |k.therm β τ x - k.therm β σ x|)) ≤
      (1 + |β|) * variation σ τ := by
    rw [sum_add_distrib, add_mul, one_mul]
    exact add_le_add_right (k.therm_L1 β σ τ) _
  constructor
  · refine le_trans (sum_le_sum fun x _ => ?_) h
    rw [eta, eta, sub_sub_sub_comm]
    exact abs_sub _ _
  refine le_trans (sum_le_sum fun x _ => ?_) h
  rw [damp, damp, sub_sub_sub_cancel_left,
    show spin σ x * k.therm β σ x - spin τ x * k.therm β τ x =
      (spin σ x - spin τ x) * k.therm β σ x -
        spin τ x * (k.therm β τ x - k.therm β σ x) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, spin_abs, one_mul, abs_sub_comm (spin σ x)]
  exact add_le_add_left (mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_lt_one _).le) _

end Kac

variable {G : Type*} [AddCommGroup G] [Fintype G] (p : G → ℝ)

def avg (f : G → ℝ) (x : G) := ∑ z, p z * f (x+z)

theorem avg_diff {P : ℝ} (hp : ∀ z, 0 ≤ p z) (hu : ∀ z, p z ≤ P)
    (f g : G → ℝ) (x : G) :
    |avg p f x - avg p g x| ≤ P * ∑ i, |f i - g i| := by
  unfold avg
  rw [← sum_sub_distrib,
    ← Equiv.sum_comp (Equiv.addLeft x) (fun i => |f i - g i|), mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hp _)]
  exact mul_le_mul_of_nonneg_right (hu _) (abs_nonneg _)

namespace Kac
variable (k : Kac G) (β : ℝ)

def barEta (σ : Config G) (x : G) :=
  avg p (k.eta β σ) x / avg p (k.damp β σ) x

theorem avg_damp_lower (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1) (σ : Config G) (x : G) :
    lower β ≤ avg p (k.damp β σ) x := by
  calc
    _ = ∑ z, p z * lower β := by rw [← sum_mul, hs, one_mul]
    _ ≤ _ := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (k.damp_bounds β σ (x+z)).1 (hp z)

theorem barEta_bound (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1) (σ : Config G) (x : G) :
    |k.barEta p β σ x| ≤ 1 := by
  have h := (lower_pos β).trans_le (k.avg_damp_lower p β hp hs σ x)
  rw [barEta, abs_div, abs_of_pos h, div_le_iff₀ h, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul, abs_of_nonneg (hp _), eta_eq, abs_mul, spin_abs, one_mul,
    abs_of_pos (k.damp_pos _ _ _)]

theorem residual_ratio (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1) (σ : Config G) (x : G) :
    k.eta β σ x - k.damp β σ x * k.barEta p β σ x =
      (∑ z, p z * k.residualPair β x (x+z) σ) / avg p (k.damp β σ) x := by
  have h := (lower_pos β).trans_le (k.avg_damp_lower p β hp hs σ x)
  rw [barEta, eq_div_iff h.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ h.ne']
  simp only [avg, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [residualPair_eq]
  ring

variable [DecidableEq G]

theorem avg_damp_variation {P : ℝ} (hp : ∀ z, 0 ≤ p z) (hu : ∀ z, p z ≤ P)
    (σ : Config G) (x y z : G) :
    |avg p (k.damp β (exch y z σ)) x - avg p (k.damp β σ) x| ≤ P * ((1 + |β|) * 4) := by
  have hP := (hp 0).trans (hu 0)
  exact (avg_diff p hp hu _ _ _).trans (mul_le_mul_of_nonneg_left
    ((k.residual_L1 β σ _).2.trans
      (mul_le_mul_of_nonneg_left (variation_swap _ _ _) (by positivity))) hP)

theorem barEta_variation {P : ℝ} (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1)
    (hu : ∀ z, p z ≤ P) (σ : Config G) (x y z : G) :
    |k.barEta p β (exch y z σ) x - k.barEta p β σ x| ≤
      2 * (P * ((1 + |β|) * 4)) / lower β := by
  let τ := exch y z σ
  have hP := (hp 0).trans (hu 0)
  have hn (ρ : Config G) := (lower_pos β).trans_le (k.avg_damp_lower p β hp hs ρ x)
  refine (quotient_change _ _ _ _ (hn τ) (hn σ)).trans
    (div_le_div₀ (by positivity) ?_ (lower_pos β) (k.avg_damp_lower p β hp hs τ x))
  rw [two_mul, abs_sub_comm (avg p (k.damp β σ) x)]
  exact add_le_add ((avg_diff p hp hu _ _ _).trans (mul_le_mul_of_nonneg_left
    ((k.residual_L1 β σ τ).1.trans
      (mul_le_mul_of_nonneg_left (variation_swap _ _ _) (by positivity))) hP))
    ((mul_le_of_le_one_left (abs_nonneg _) (k.barEta_bound p β hp hs σ x)).trans
      (k.avg_damp_variation p β hp hu σ x y z))

end Kac
end Kawasaki

