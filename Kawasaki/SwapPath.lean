import Kawasaki.Transport
import Mathlib.GroupTheory.Perm.Sign

/-! §5, l:path. A translated exchange is decomposed into two scales of swaps.
The number of partial changes is tracked separately from the total path length. -/
open Equiv Finset Real
noncomputable section
namespace Kawasaki

theorem weighted_cauchy {A : Type*} [Fintype A] (w f g : A → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∑ a, w a * f a * g a ≤ √(∑ a, w a * f a ^ 2) * √(∑ a, w a * g a ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun a => √(w a) * f a)
    (fun a => √(w a) * g a)
  simpa only [mul_pow, sq_sqrt (hw _), mul_mul_mul_comm (√(w _)) _ (√(w _)),
    ← sq, mul_assoc] using h

theorem weighted_triangle {A : Type*} [Fintype A] (w f g : A → ℝ) (hw : ∀ a, 0 ≤ w a) :
    √(∑ a, w a * (f a + g a) ^ 2) ≤
      √(∑ a, w a * f a ^ 2) + √(∑ a, w a * g a ^ 2) := by
  have hp (u : A → ℝ) : 0 ≤ ∑ a, w a * u a ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, sq_sqrt (hp f), sq_sqrt (hp g), mul_assoc]
  refine le_trans (b := (∑ a, w a * f a ^ 2) + 2 * (∑ a, w a * f a * g a) +
    ∑ a, w a * g a ^ 2) ?_ (add_le_add_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (weighted_cauchy w f g hw) (by norm_num : (0 : ℝ) ≤ 2)) _) _)
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact le_of_eq (sum_congr rfl (fun i _ => by ring))

namespace SwapPath
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- One permutation for each choice of the initial site. -/
abbrev Family (G : Type*) := G → Perm G

def post (P : Family G) (u v : G) : Family G :=
  fun x => P x * swap (x + u) (x + v)

def Near (P : Family G) (d : ℕ) : Prop :=
  ∀ x σ, variation σ (σ ∘ P x) ≤ 4 * d

omit [DecidableEq G] [AddCommGroup G] in
theorem Near.mono {P : Family G} {d e : ℕ} (hp : Near P d) (h : d ≤ e) : Near P e :=
  fun x σ => (hp x σ).trans (by gcongr)

theorem Near.post {P : Family G} {d : ℕ} (hp : Near P d) (u v : G) :
    Near (post P u v) (d+1) := by
  intro x σ
  refine (variation_tri σ (σ ∘ P x) _).trans (le_trans
    (add_le_add (hp x σ) (variation_swap (σ ∘ P x) (x + u) (x + v))) ?_)
  push_cast
  linarith

def length (w g : Config G → ℝ) (P Q : Family G) :=
  √(∑ a : G × Config G, w a.2 * (g (a.2 ∘ Q a.1) - g (a.2 ∘ P a.1)) ^ 2)

variable {w g : Config G → ℝ}

omit [AddCommGroup G] in
theorem triangle (hw : ∀ σ, 0 ≤ w σ) (g : Config G → ℝ) (P Q R : Family G) :
    length w g P R ≤ length w g P Q + length w g Q R := by
  simpa only [length, sub_add_sub_cancel'] using weighted_triangle
    (fun a : G × Config G => w a.2)
    (fun a => g (a.2 ∘ Q a.1) - g (a.2 ∘ P a.1))
    (fun a => g (a.2 ∘ R a.1) - g (a.2 ∘ Q a.1)) (fun a => hw a.2)

/-- A bound for displacement z, valid after up to d outstanding transpositions. -/
def Move (w g : Config G → ℝ) (d : ℕ) (z : G) (A : ℝ) : Prop :=
  ∀ P, Near P d → ∀ u, length w g P (post P u (u+z)) ≤ A

variable {d e n k : ℕ} {z a b : G} {A B : ℝ}

theorem Move.mono (hz : Move w g d z A) (h : e ≤ d) (hle : A ≤ B) :
    Move w g e z B :=
  fun P hp u => (hz P (hp.mono h) u).trans hle

theorem move_zero (ha : 0 ≤ A) : Move w g d 0 A := by
  intro P _ u
  have eq : post P u (u+0) = P := by
    ext x i
    simp [post]
  rw [eq]
  simpa [length] using ha

theorem Move.neg (hz : Move w g d z A) : Move w g d (-z) A := by
  intro P hp u
  have eq : post P u (u + -z) = post P (u + -z) (u + -z + z) := by
    funext x
    simp only [post, neg_add_cancel_right]
    rw [swap_comm]
  rw [eq]
  exact hz P hp _

theorem Move.add (hw : ∀ σ, 0 ≤ w σ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : Move w g (d + 2) a A) (hv : Move w g (d + 2) b B) :
    Move w g d (a + b) (2 * A + B) := by
  by_cases h0 : a + b = 0
  · rw [h0]; exact move_zero (by positivity)
  by_cases hb' : b = 0
  · rw [hb', add_zero]; exact hu.mono (by omega) (by linarith)
  intro P hp u
  let v := u + a
  let r := v + b
  let Q := post P u v
  let R := post Q v r
  have hq : Near Q (d + 1) := hp.post _ _
  have hr : Near R (d + 2) := hq.post _ _
  have he : post P u (u + (a + b)) = post R u v := by
    rw [← add_assoc]
    change post P u r = post (post (post P u v) v r) u v
    funext x
    have hvx : x + r ≠ x + v := by simp [r, hb']
    have hux : x + r ≠ x + u := by simp [r, v, add_assoc, h0]
    simp only [post]
    rw [mul_assoc, mul_assoc, swap_comm (x+v) (x+r), ← mul_assoc (swap _ _),
      swap_comm (x+u) (x+v), swap_mul_swap_mul_swap hvx hux]
  rw [he, two_mul, add_right_comm]
  refine (triangle hw g P R _).trans (add_le_add ?_ (hu R hr u))
  exact (triangle hw g P Q R).trans
    (add_le_add (hu P (hp.mono (by omega)) u) (hv Q (hq.mono (by omega)) v))

theorem Move.repeat (hw : ∀ σ, 0 ≤ w σ) (ha : 0 ≤ A)
    (hz : Move w g (d + 2*n) z A) : Move w g d (n • z) (2 * n * A) := by
  induction n generalizing d with
  | zero =>
    rw [zero_smul]
    exact move_zero (by simp)
  | succ n ih =>
    rw [succ_nsmul', Nat.cast_succ, show 2 * ((n : ℝ) + 1) * A = 2 * A + 2 * n * A by ring]
    exact Move.add hw ha (by positivity) (hz.mono (by omega) le_rfl)
      (ih (hz.mono (by omega) le_rfl))

/-- First exchange the endpoints of blocks of size k. Then exchange the two
remaining endpoints. At most 4k+2 elementary transpositions are outstanding. -/
theorem Move.blocks (hw : ∀ σ, 0 ≤ w σ) (ha : 0 ≤ A) (hk : 0 < k) (hn : n ≤ k^2)
    (hz : Move w g (d + 4*k + 2) z A) : Move w g d (n • z) (10 * k^2 * A) := by
  let q := n / k
  let r := n % k
  have hq : q ≤ k := Nat.div_le_of_le_mul (by simpa [sq] using hn)
  have hr : r < k := Nat.mod_lt n hk
  have hblock : Move w g (d+2+2*q) (k • z) (2 * k * A) :=
    Move.repeat hw ha (hz.mono (by omega) le_rfl)
  have hmain : Move w g (d+2) (q • k • z) (2 * q * (2 * k * A)) :=
    Move.repeat hw (by positivity) hblock
  have hlast : Move w g (d+2) (r • z) (2 * r * A) :=
    Move.repeat hw ha (hz.mono (by omega) le_rfl)
  have he : n • z = q • k • z + r • z := by
    rw [← mul_nsmul, ← add_nsmul, show k * q + r = n from Nat.div_add_mod n k]
  rw [he]
  refine (Move.add hw (by positivity) (by positivity) hmain hlast).mono le_rfl ?_
  have hr' : (r : ℝ) ≤ (k : ℝ)^2 := by
    exact_mod_cast (hr.le.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) k))
  have hq' : (q : ℝ) * k ≤ (k : ℝ)^2 := by
    rw [sq]; gcongr
  rw [show 2 * (2 * (q : ℝ) * (2 * k * A)) + 2 * r * A =
    (8 * (q * (k : ℝ)) + 2 * r) * A by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) ha

theorem Move.signed_blocks (hw : ∀ σ, 0 ≤ w σ) (ha : 0 ≤ A) (hk : 0 < k)
    {j : ℤ} (hj : j.natAbs ≤ k^2) (hz : Move w g (d + 4*k + 2) z A) :
    Move w g d (j • z) (10 * k^2 * A) := by
  have h := hz.blocks hw ha hk hj
  cases j with
  | ofNat j => simpa using h
  | negSucc j => rw [show (Int.negSucc j) = -((↑(j+1) : ℤ)) by omega, neg_smul, natCast_zsmul]
                 exact h.neg

theorem two_axes (hw : ∀ σ, 0 ≤ w σ) (ha : 0 ≤ A) (hk : 0 < k)
    {i j : ℤ} (hi : i.natAbs ≤ k^2) (hj : j.natAbs ≤ k^2)
    (hu : Move w g (4*k+4) a A) (hv : Move w g (4*k+4) b A) :
    Move w g 0 (i • a + j • b) (30 * k^2 * A) := by
  have hi' : Move w g (0+2) (i • a) (10 * k^2 * A) :=
    Move.signed_blocks hw ha hk hi (hu.mono (by omega) le_rfl)
  have hj' : Move w g (0+2) (j • b) (10 * k^2 * A) :=
    Move.signed_blocks hw ha hk hj (hv.mono (by omega) le_rfl)
  exact (Move.add hw (by positivity) (by positivity) hi' hj').mono le_rfl (by linarith)

theorem Move.cost (h : Move w g 0 z A) :
    (∑ x, ∑ σ, w σ * (g (exch x (x+z) σ) - g σ)^2) ≤ A^2 := by
  have hn : Near (fun _ => (1 : Perm G)) 0 := by
    intro x σ
    change variation σ σ ≤ _
    simp
  have hz := h _ hn 0
  simp only [length, post, Fintype.sum_prod_type, zero_add, add_zero, one_mul] at hz
  exact (Real.sqrt_le_iff.mp (show √(∑ x, ∑ σ, w σ * (g (exch x (x+z) σ) - g σ)^2)
    ≤ A from hz)).2

end SwapPath
end Kawasaki

