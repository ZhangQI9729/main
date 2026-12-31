import Kawasaki.WalkFourier

/-! Gram estimate for the difference of two truncations. The
cross-covariance is coupled on the same Gaussian coordinates. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Chaos
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}

variable {ι : Type} [Fintype ι] {u : ι → ℝ} {g : Grid N → ℝ}
    {A B' : Grid N → ι → ℝ}

def pairRows (A B' : Grid N → ι → ℝ) (z : Bool × Grid N) := if z.1 then A z.2 else B' z.2
def signed (g : Grid N → ℝ) (z : Bool × Grid N) := if z.1 then g z.2 else -g z.2

def linked (u : ι → ℝ) (A B' : Grid N → ι → ℝ) (w : Grid N → ℝ) :=
  ∀ x y, (cov u (A x) (B' y) : ℂ) = symbol w (x-y)

structure Compatible (u : ι → ℝ) (A B' : Grid N → ι → ℝ)
    (a b c : Grid N → ℝ) (W D : ℝ) : Prop where
  big : 1 ≤ W
  small : 0 ≤ D
  left : linked u A A a
  right : linked u B' B' b
  cross : linked u A B' c
  pos₁ : ∀ k, 0 ≤ a k
  pos₂ : ∀ k, 0 ≤ b k
  pos₃ : ∀ k, 0 ≤ c k
  mass₁ : ∑ k, a k ≤ W
  mass₂ : ∑ k, b k ≤ W
  mass₃ : ∑ k, c k ≤ W
  dist₁ : ∀ k, |a k - c k| ≤ D
  dist₂ : ∀ k, |b k - c k| ≤ D

variable {a b c : Grid N → ℝ}

theorem cov_comm (u x y : ι → ℝ) : cov u x y = cov u y x := by
  unfold cov; simp_rw [mul_comm (x _) (y _)]

theorem paired_gram (h : Compatible u A B' a b c W D) (m : ℕ) (g : Grid N → ℝ) :
    gram u m univ (pairRows A B') (signed g) =
      walk a (intensity g) m 0 - walk c (intensity g) m 0 +
        (walk b (intensity g) m 0 - walk c (intensity g) m 0) := by
  have he : (∑ x, ∑ y, g x * g y * cov u (B' x) (A y) ^ m) =
      ∑ x, ∑ y, g x * g y * cov u (A x) (B' y) ^ m := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [cov_comm,mul_comm (g x)]
  have expand (F : Bool × Grid N → ℝ) : (∑ z, F z) = ∑ x, F (true,x) + ∑ x, F (false,x) := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [gram,expand,signed,pairRows,
    Bool.false_eq_true,if_false,if_true,mul_neg,neg_mul,neg_neg,sum_neg_distrib,sum_add_distrib,
    he,tested_eq g m h.left,tested_eq g m h.right,tested_eq g m h.cross]
  ring

theorem Compatible.estimate (h : Compatible u A B' a b c W D)
    (h₁ : ∀ i, intensity g i ≤ 1) (h₂ : ∑ i, intensity g i ≤ L)
    (hm : m ≤ 4) :
    gram u m univ (pairRows A B') (signed g) ≤
      8*W^4*min 1 (D*L) := by
  have hw : 0 ≤ W := zero_le_one.trans h.big
  have hd := h.small
  have hg := intensity_nonneg g
  have hl := (sum_nonneg (fun i _ => hg i)).trans h₂
  have he := pow_le_pow_right₀ h.big hm
  rw [paired_gram h,mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · have hu := walk_nonneg h.pos₃ hg m 0
    linarith [(walk_bound h.pos₁ h₁ h.mass₁ m 0).trans he,
      (walk_bound h.pos₂ h₁ h.mass₂ m 0).trans he,show 0 ≤ W^4 by positivity]
  have hh : (m:ℝ) * W^m * D * ∑ k, intensity g k ≤ 4 * W^4 * D * L := by
    gcongr
    · exact sum_nonneg fun i _ => hg i
    · exact_mod_cast hm
  have h₃ := (le_abs_self _).trans ((walk_difference h.pos₁ h.pos₃ hg h.mass₁ h.mass₃ h.dist₁ h.small
    h.big m 0).trans hh)
  have h₄ := (le_abs_self _).trans ((walk_difference h.pos₂ h.pos₃ hg h.mass₂ h.mass₃ h.dist₂ h.small
    h.big m 0).trans hh)
  linarith

end Kawasaki.Chaos
