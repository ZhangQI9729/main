import Kawasaki.EnergyPolynomialTests

/-! A test estimate linear in the H¹ size of the difference. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {e u v z w f g x y : Grid N → ℝ}
  {M ν A χ T C D B K L t s : ℝ}
open Auxiliary (cx)

theorem cube_expand (hu : u = x-z) (hv : v = y-z) (hw : w = x-y) (t : ℝ) :
    dot e (poly 3 t x - poly 3 t y) =
      3*dot (e*w) (poly 2 t z) + 3*dot (e*w*u) z + 3*dot (e*w*v) z +
      dot (e*w) (u*u) + dot (e*w) (u*v) + dot (e*w) (v*v) := by
  simp only [hu,hv,hw,dot,gridPair,← mul_add,
    mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [Pi.sub_apply,Pi.mul_apply,poly,H_three,H_two]
  ring

def testSize (ρ : Plane → ℝ) (t : ℝ) (z u v : Grid N → ℝ) :=
  size ρ (poly 2 t z) + size ρ z * (one u + one v) + two (u*u) + two (v*v)

theorem TestBound.ordinary_pair (h : TestBound ρ C) (e w y : Grid N → ℝ) :
    |dot (e*w) y| ≤ C * one e * one w * two y := by
  apply (dot_norm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (two_nonneg _)
  rw [two,cx_mul]
  exact (fourth _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h.ordinary (one_nonneg _)) (one_nonneg _))

theorem TestBound.cube (h : TestBound ρ C) (hN : 16 ≤ N)
    (hu : u = x-z) (hv : v = y-z) (hw : w = x-y) (e : Grid N → ℝ) (t : ℝ) :
    |dot e (poly 3 t x - poly 3 t y)| ≤
      3*C*one e*one w*testSize ρ t z u v := by
  have ha := h.twoH _ hN e w (poly 2 t z)
  have hb := h.threeH _ hN e w u z
  have hc := h.threeH _ hN e w v z
  have hd := h.ordinary_pair e w (u*u)
  have he := h.ordinary_pair e w (v*v)
  have hn := mul_nonneg (mul_nonneg h.pos.le (one_nonneg e)) (one_nonneg w)
  have hf := (h.ordinary_pair e w (u*v)).trans (mul_le_mul_of_nonneg_left (mixed_sq u v) hn)
  rw [cube_expand hu hv hw,testSize]
  rw [abs_le] at ha hb hc hd he hf ⊢
  constructor <;> linarith [mul_nonneg hn (two_nonneg (u*u)),mul_nonneg hn (two_nonneg (v*v))]

end Kawasaki.Energy

