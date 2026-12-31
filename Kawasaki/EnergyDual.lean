import Kawasaki.EnergyInterpolation
import Kawasaki.RealGridNorm

/-! Uniform real-valued duality estimates for the three terms that
occur when testing a difference against the cutoff field. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {N : ℕ} {f g v w z u r x y : Grid N → ℝ} {C D F R Z : ℝ} {B P U G L E : ℝ}
open Auxiliary (cx gn)

def dot (f g : Grid N → ℝ) := gridPair (mesh N) f g
def one (f : Grid N → ℝ) := first (cx f)
def two (f : Grid N → ℝ) := second (cx f)
def size (ρ : Plane → ℝ) (z : Grid N → ℝ) := gn ρ (-(1/8)) z

theorem dot_eq (f g : Grid N → ℝ) : |dot f g| = ‖gridDual (cx f) (cx g)‖ := by
  unfold cx
  rw [gridDual_real,Complex.norm_real,Real.norm_eq_abs]; rfl

theorem cx_mul (f g : Grid N → ℝ) : cx (f*g) = cx f * cx g := by
  ext x; simp [cx]

theorem two_sq (f : Grid N → ℝ) : two f ^ 2 = dot f f := by
  simp only [two,second_sq,gridL2Sq,cx,Complex.norm_real,norm_eq_abs,sq_abs,
    dot,gridPair,← sq]

theorem one_nonneg (f : Grid N → ℝ) : 0 ≤ one f := first_pos _
theorem two_nonneg (f : Grid N → ℝ) : 0 ≤ two f := second_pos _
theorem size_nonneg (ρ : Plane → ℝ) (z : Grid N → ℝ) : 0 ≤ size ρ z := Auxiliary.gn_pos _ _ _

theorem first_one (N : ℕ) : first (1 : Grid N → ℂ) = 1 := by
  have he : (1 : Grid N → ℂ) = mode 0 := funext fun x => (mode_zero_left x).symm
  have hh : first (1 : Grid N → ℂ)^2 = 1 := by
    rw [← cost_sum,he,sum_eq_single 0]
    · simp [cost,dft_mode,mult,omega_len]
    · intro b _ hb
      simp [cost,dft_mode,Ne.symm hb]
    · simp
  nlinarith [first_pos (1 : Grid N → ℂ)]

structure Dual (ρ : Plane → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  linear : ∀ N, 16 ≤ N → ∀ w z : Grid N → ℝ, |dot w z| ≤ C * size ρ z * one w
  rough : ∀ N, 16 ≤ N → ∀ (f z : Grid N → ℝ) (P E : ℝ), 0 ≤ P →
    P*(gridL1 (cx f) + gridModulus (1/4) (cx f)) ≤ 2*coeffCost*E^2 →
    P*|dot f z| ≤ C*size ρ z*E^2

theorem dual_exists (H : Cutoff ρ) : ∃ C, Dual ρ C := by
  obtain ⟨B,hB,hb⟩ := H.grid_duality (by norm_num : (0:ℝ) < 1/4) (by norm_num : 1/8 < (1:ℝ)/4)
  obtain ⟨F,hF,hf⟩ := H.grid_triple zero_lt_one le_rfl (by norm_num : (1:ℝ)/8 < 1)
  have h := coeff_pos
  refine ⟨F+B*(2*coeffCost),by positivity,?_,?_⟩
  · intro N hN w z
    rw [dot_eq]
    have ht := hf N hN (cx w) 1 (cx z)
    rw [mul_one,show √(gridHSq 1 (1 : Grid N → ℂ)) = 1 from first_one N,mul_one] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (size_nonneg ρ z))
      (one_nonneg w))
  intro N hN f z P E hp hu
  rw [dot_eq]
  have hz := size_nonneg ρ z
  apply (mul_le_mul_of_nonneg_left (hb N hN (cx f) (cx z)) hp).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hu (mul_nonneg hB.le hz)).trans
  change B*size ρ z * _ ≤ _
  nlinarith [mul_nonneg (mul_nonneg hF.le hz) (sq_nonneg E)]

namespace Dual
variable (h : Dual ρ C)
include h

theorem square (hN : 16 ≤ N) (z : Grid N → ℝ)
    (hP : 1 ≤ P) (hw : one w ≤ E) (he : two w * P^4 ≤ E) :
    P^2 * |dot (w*w) z| ≤ C*size ρ z*E^2 := by
  apply h.rough N hN _ _ _ _ (sq_nonneg _)
  rw [cx_mul]
  exact dual_square hP hw he

theorem third (hN : 16 ≤ N) (z : Grid N → ℝ)
    (hP : 1 ≤ P) (hw : one w ≤ E) (he : two w * P^4 ≤ E)
    (hvw : two (v*w) ≤ E) (hv : v = w ∨ one v ≤ P^8) :
    P*|dot (v*w*w) z| ≤ C*size ρ z*E^2 := by
  apply h.rough N hN _ _ _ _ (zero_le_one.trans hP)
  rw [cx_mul,cx_mul]
  unfold two at hvw
  rw [cx_mul] at hvw
  exact dual_third hP hw he hvw (hv.imp (congrArg cx) id)

end Dual
end Kawasaki.Energy

