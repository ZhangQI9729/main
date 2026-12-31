import Kawasaki.LinearAnnulus
import Kawasaki.ThermalTemperature
import Kawasaki.BondBound

/-! §5, l:ann. Nonlinear residual and normalized annular average. -/
open Filter Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
namespace Kac
variable {N : ℕ} (K : Kac (Grid N)) (γ : ℝ)

def fieldRatio (σ : Config (Grid N)) := 1+K.maxField σ/γ

variable {K γ} {β u g : ℝ}

theorem ratio_one (K : Kac (Grid N)) (hγ : 0 < γ) (σ : Config (Grid N)) :
    1 ≤ K.fieldRatio γ σ :=
  le_add_of_nonneg_right (div_nonneg (K.maxField_nonneg σ) hγ.le)

theorem ratio_three (K : Kac (Grid N)) (hγ : 0 < γ) (σ : Config (Grid N)) :
    K.fieldRatio γ σ ≤ K.fieldRatio γ σ ^ 3 :=
  le_self_pow₀ (K.ratio_one hγ σ) (by decide)

theorem field_ratio (K : Kac (Grid N)) (hγ : 0 < γ) (σ : Config (Grid N)) (x : Grid N) :
    |K.field σ x| ≤ γ * K.fieldRatio γ σ := by
  apply (K.maxField_ge σ x).trans
  rw [fieldRatio, mul_add, mul_one, mul_div_cancel₀ _ hγ.ne']
  exact le_add_of_nonneg_left hγ.le

theorem temperature_bound (hβ : |β-1| ≤ u) (h1 : u ≤ 1) : |β| ≤ 2 := by
  have hh := (abs_le.mp hβ)
  rw [abs_le]
  constructor <;> linarith

theorem thermal_error (K : Kac (Grid N)) (hγ : 0 < γ)
    (h1 : u ≤ 1) (hβ : |β-1| ≤ u) (hs : γ^2 ≤ g^4*u)
    (σ : Config (Grid N)) (x : Grid N) :
    |K.field σ x - K.therm β σ x| ≤ (1+8*g^4)*γ*K.fieldRatio γ σ^3*u := by
  let Y := K.fieldRatio γ σ
  have hY : 0 < Y := zero_lt_one.trans_le (K.ratio_one hγ σ)
  have ht := temperature_bound hβ h1
  have hr : |K.field σ x - β*K.field σ x| ≤ u*(γ*Y^3) := by
    rw [abs_sub_comm, ← sub_one_mul]
    exact abs_prod_bound hβ ((K.field_ratio hγ σ x).trans
      (mul_le_mul_of_nonneg_left (K.ratio_three hγ σ) hγ.le))
  have hh : |β*K.field σ x - K.therm β σ x| ≤ 8*g^4*u*(γ*Y^3) := by
    rw [abs_sub_comm]
    apply (tanh_cubic _).trans
    apply (pow_le_pow_left₀ (abs_nonneg _) (abs_prod_bound ht (K.field_ratio hγ σ x)) 3).trans
    change (2*(γ*Y))^3 ≤ _
    linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ γ*Y^3 by positivity)]
  apply (abs_sub_le _ (β*K.field σ x) _).trans
  exact (add_le_add hr hh).trans_eq (by unfold Y; ring)

theorem lower_mono_two (h : |β| ≤ 2) : lower 2 ≤ lower β := by
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  apply add_le_add le_rfl
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by norm_num))

theorem bar_bound {p : Grid N → ℝ} (hp : ∀ z, 0 ≤ p z) (hm : ∑ z, p z = 1)
    (hγ : 0 < γ) (hu : 0 < u) (h1 : u ≤ 1) (hβ : |β-1| ≤ u) (hs : γ^2 ≤ g^4*u)
    {C : ℝ} (hc : 0 < C) (σ : Config (Grid N)) (x : Grid N)
    (hlin : |avg p (K.defect (spin σ)) x| ≤ C*u*(γ+K.maxField σ)) :
    |K.barEta p β σ x| ≤ γ * ((C+1+8*g^4)/lower 2 * K.fieldRatio γ σ^3) * u := by
  have hy := zero_lt_one.trans_le (K.ratio_one hγ σ)
  have hd := (lower_mono_two (temperature_bound hβ h1)).trans (K.avg_damp_lower p β hp hm σ x)
  have hpos := lower_pos 2
  have he : K.eta β σ = K.defect (spin σ) + (K.field σ - K.therm β σ) := by
    ext y
    simp only [eta, defect, field, Pi.sub_apply, Pi.add_apply]; ring
  rw [barEta, abs_div, abs_of_pos (hpos.trans_le hd), div_le_iff₀ (hpos.trans_le hd),
    he, avg_add, Pi.add_apply]
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (by positivity))
  have ht := avg_contraction hp hm (f := K.field σ - K.therm β σ)
    (K.thermal_error hγ h1 hβ hs σ) x
  have hh : γ + K.maxField σ ≤ γ * K.fieldRatio γ σ ^ 3 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (K.ratio_three hγ σ) hγ.le)
    rw [fieldRatio, mul_add, mul_one, mul_div_cancel₀ _ hγ.ne']
  refine (abs_sum_bound (hlin.trans (mul_le_mul_of_nonneg_left hh (by positivity))) ht).trans ?_
  exact le_of_eq (by field_simp; ring)

end Kac
end Kawasaki
