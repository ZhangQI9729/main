import Kawasaki.UniformLp

/-! A polynomial truncation estimate for the first three compensated iterated integrals. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {x y z u v r A B : ℝ} {j : ℕ}

def jumpForm (j : ℕ) (x y z : ℝ) := H j x y + if j = 3 then 2*z else 0

@[simp] theorem form_one (x y z : ℝ) : jumpForm 1 x y z = x := by simp [jumpForm]

@[simp] theorem form_two (x y z : ℝ) : jumpForm 2 x y z = x^2 - y := by
  simp [jumpForm,H_two]

@[simp] theorem form_three (x y z : ℝ) : jumpForm 3 x y z = x^3 - 3*y*x + 2*z := by
  simp [jumpForm,H_three]

theorem form_zero (hj : 1 ≤ j) (hj' : j ≤ 3) : jumpForm j 0 0 0 = 0 := by
  interval_cases j <;> norm_num

theorem form_cont (hj : j ≤ 3) :
    Continuous (fun p : ℝ × ℝ × ℝ => jumpForm j p.1 p.2.1 p.2.2) := by
  interval_cases j
  · simpa [jumpForm] using (continuous_const (X := ℝ × ℝ × ℝ) (y := (1:ℝ)))
  all_goals simp only [form_one,form_two,form_three]; fun_prop

theorem product_gap (hx : |x| ≤ B) (hv : |v| ≤ B) (hd : |x-u| ≤ A)
    (he : |y-v| ≤ A) : |x*y-u*v| ≤ 2*A*B := by
  have ha := (abs_nonneg _).trans hd
  have hb := (abs_nonneg _).trans hx
  rw [show x*y-u*v = x*(y-v)+(x-u)*v by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hx he (abs_nonneg _) hb)
    (mul_le_mul hd hv (abs_nonneg _) ha)).trans_eq (by ring)

theorem cube_gap (hx : |x| ≤ B) (hu : |u| ≤ B) (hd : |x-u| ≤ A) :
    |x^3-u^3| ≤ 3*A*B^2 := by
  have ha := (abs_nonneg _).trans hd
  have hb := (abs_nonneg _).trans hx
  rw [show x^3-u^3 = (x-u)*(x^2+x*u+u^2) by ring,abs_mul]
  have he : |x^2+x*u+u^2| ≤ 3*B^2 := by
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_pow,abs_pow]
    linarith [pow_le_pow_left₀ (abs_nonneg _) hx 2,pow_le_pow_left₀ (abs_nonneg _) hu 2,
      mul_le_mul hx hu (abs_nonneg _) hb]
  exact (mul_le_mul hd he (abs_nonneg _) ha).trans_eq (by ring)

theorem form_gap (hj : 1 ≤ j) (hj' : j ≤ 3) (hb : 1 ≤ B)
    (hx : |x| ≤ B) (hu : |u| ≤ B) (hv : |v| ≤ B)
    (hd : |x-u| ≤ A) (he : |y-v| ≤ A) (hf : |z-r| ≤ A) :
    |jumpForm j x y z - jumpForm j u v r| ≤ 11*A*B^2 := by
  have ha := (abs_nonneg _).trans hd
  have h1 := mul_le_mul_of_nonneg_left hb ha
  have h2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hb (by decide : (2:ℕ) ≠ 0)) ha
  have h3 : 0 ≤ A*B^2 := by positivity
  interval_cases j
  · rw [form_one,form_one]; linarith
  · rw [form_two,form_two,sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    rw [sq,sq]
    linarith [product_gap hx hu hd hd]
  rw [form_three,form_three,show (x^3-3*y*x+2*z)-(u^3-3*v*u+2*r) =
    ((x^3-u^3)-3*(x*y-u*v))+2*(z-r) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [cube_gap hx hu hd,product_gap hx hv hd he]

end Kawasaki.JumpSystem

