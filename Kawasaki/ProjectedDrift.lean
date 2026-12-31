import Kawasaki.TranslatedNoise

/-! Coercivity after subtracting the average of the polynomial.
Every other term is at most one integer power below the total. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
variable {u v b L : ℝ}
variable {A : ℝ}

def driftLoad (D r A : ℝ) := (2*|r|+7*(D/3))*(3*A)

theorem driftLoad_pos (hD : 0 < D) (hA : 0 < A) (r : ℝ) :
    0 < driftLoad D r A := by unfold driftLoad; positivity

theorem testCov_polynomial (f y z : Grid N → ℝ) (D r C : ℝ) :
    testCov f (fun i => polynomialForce D r C ((y+z) i)) =
      r*(testCov f y + testCov f z) -
        D/3 * (testCov f (y^3) + 3*testCov f (y^2*z) +
        3*testCov f (y*wick C 2 z) + testCov f (wick C 3 z)) := by
  have he : (fun i => H 3 ((y+z) i) C) = fun i => (y^3) i +
      3*(y^2*z) i + 3*(y*wick C 2 z) i + wick C 3 z i := by
    funext i
    simp only [Pi.add_apply,H_cubic_shift,Pi.pow_apply,Pi.mul_apply,wick]
    ring
  unfold polynomialForce
  rw [testCov_sub,testCov_scale,testCov_scale,he]
  simp only [testCov_add,testCov_scale]
  rw [show testCov f (y+z) = _ from testCov_add f y z]

theorem Mixed.drift (h : Mixed ρ p L A) (hA : 0 < A)
    (H : Cutoff ρ) (hN : 16 ≤ N) (hy : PowerCap y p L b)
    (hD : 0 < D) (r C : ℝ) (z : Grid N → ℝ) :
    testCov (y^(p-1)) (fun i => polynomialForce D r C ((y+z) i)) +
      D/3 * testCov (y^(p-1)) (y^3) ≤
      driftLoad D r A * wickSize ρ (-(gain p/2)) C z * b^(degree p-1) := by
  let s := -(gain p/2)
  let F := y^(p-1)
  let P := wickSize ρ s C z
  let R := 3*A*P*b^(degree p-1)
  have hb := hy.pos
  have hbound (j : ℕ) (hj : j ≤ 2) (f : Grid N → ℝ) (hf : gn ρ s f ≤ P) :
      |testCov F (y^j*f)| ≤ R :=
    (h.projected hA hN hy hj f).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity))
  have h1 := hbound 1 (by decide) 1 ((gn_one H _ _).trans (wickSize_one ρ s C z))
  have h2 : gn ρ s z ≤ P ∧ gn ρ s (wick C 2 z) ≤ P ∧ gn ρ s (wick C 3 z) ≤ P := by
    unfold P wickSize
    constructor
    · linarith [gn_pos ρ s (wick C 2 z),gn_pos ρ s (wick C 3 z)]
    constructor <;> linarith [gn_pos ρ s z,gn_pos ρ s (wick C 2 z),gn_pos ρ s (wick C 3 z)]
  have hz := hbound 0 (by decide) z h2.1
  have ha := hbound 2 le_rfl z h2.1
  have hc := hbound 1 (by decide) _ h2.2.1
  have hd := hbound 0 (by decide) _ h2.2.2
  simp only [pow_one,pow_zero,one_mul,mul_one] at h1 hz hc hd
  have hl : r*(testCov F y + testCov F z) ≤ |r| * (R+R) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 hz)) (abs_nonneg _)
  rw [testCov_polynomial]
  have ht := mul_le_mul_of_nonneg_left (show -(7*R) ≤
      3*testCov F (y^2*z) + 3*testCov F (y*wick C 2 z) + testCov F (wick C 3 z) from
    by linarith [(abs_le.mp ha).1,(abs_le.mp hc).1,(abs_le.mp hd).1]) (by positivity : 0 ≤ D/3)
  unfold R P F s at hl ht
  unfold driftLoad
  linarith only [hl,ht]

end Kawasaki.Auxiliary
