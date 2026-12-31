import Kawasaki.PowerDissipation

/-! Normalized grid averages for the energy identities. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}

def av (f : Grid N → ℝ) : ℝ := mesh N ^ 2 * ∑ x, f x

theorem av_mono (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (sq_nonneg _)

theorem av_nonneg (h : ∀ x, 0 ≤ f x) : 0 ≤ av f :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun x _ => h x)

theorem av_const (N : ℕ) (t : ℝ) : av (fun _ : Grid N => t) = t := by
  rw [av,sum_const,card_univ,nsmul_eq_mul,mesh_card,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (mesh_pos N).ne'),one_mul]

theorem av_le (h : ∀ x, f x ≤ t) : av f ≤ t :=
  (av_mono h).trans_eq (av_const _ _)

theorem av_abs (f : Grid N → ℝ) : |av f| ≤ av (fun x => |f x|) := by
  rw [av,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (sq_nonneg _)

theorem av_add (f g : Grid N → ℝ) :
    av (fun x => f x + g x) = av f + av g := by rw [av,sum_add_distrib,mul_add]; rfl

theorem av_sub (f g : Grid N → ℝ) :
    av (fun x => f x - g x) = av f - av g := by rw [av,sum_sub_distrib,mul_sub]; rfl

theorem av_mul (t : ℝ) (f : Grid N → ℝ) :
    av (fun x => t*f x) = t * av f := by rw [av,av,← mul_sum,mul_left_comm]

theorem av_right (t : ℝ) (f : Grid N → ℝ) :
    av (fun x => f x*t) = av f * t := by rw [av,av,← sum_mul,mul_assoc]

theorem av_comm (f : Grid N → Grid N → ℝ) :
    av (fun i => av (f i)) = av (fun j => av (fun i => f i j)) := by
  simp only [av,← mul_sum]
  rw [sum_comm]

theorem av_shift (f : Grid N → ℝ) (v : Grid N) :
    av (fun x => f (x+v)) = av f :=
  congrArg (mesh N ^ 2 * ·) (Equiv.sum_comp (Equiv.addRight v) f)

theorem av_pow (p : ℕ) (h : ∀ x, 0 ≤ f x) : (av f)^p ≤ av (fun x => f x ^ p) := by
  have ht : ∑ _x : Grid N, mesh N^2 = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul,mesh_card,inv_mul_cancel₀ (pow_ne_zero _ (mesh_pos N).ne')]
  simpa only [smul_eq_mul,← mul_sum,av] using (convexOn_pow p).map_sum_le
    (fun _ _ => sq_nonneg _) ht (p := f) (fun i _ => h i)

theorem av_cauchy (f g : Grid N → ℝ) :
    (av (fun i => f i*g i))^2 ≤ av (fun i => f i^2) * av (fun i => g i^2) := by
  rw [av,av,av,mul_pow,mul_mul_mul_comm (mesh N^2),← sq]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

def momentGrid (f : Grid N → ℝ) (p : ℕ) := av (fun x => |f x|^p)

theorem moment_nonneg (f : Grid N → ℝ) (p : ℕ) : 0 ≤ momentGrid f p :=
  av_nonneg fun _ => by positivity

theorem moment_lower (f : Grid N → ℝ) (hp : q ≤ p) :
    momentGrid f q ≤ 1+momentGrid f p := by
  rw [momentGrid,momentGrid,← av_const N 1,← av_add]
  refine av_mono fun x => ?_
  rcases le_total |f x| 1 with h|h
  · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
  exact (pow_le_pow_right₀ h hp).trans (le_add_of_nonneg_left zero_le_one)

theorem av_power_abs (f : Grid N → ℝ) (p : ℕ) : |av (f^p)| ≤ momentGrid f p := by
  simpa only [momentGrid,Pi.pow_apply,abs_pow] using av_abs (f^p)

theorem av_cx (f : Grid N → ℝ) : gridL2Sq (cx f) = momentGrid f 2 := by
  simp only [gridL2Sq,cx,Complex.norm_real,Real.norm_eq_abs,momentGrid,av]

end Kawasaki.Auxiliary
