import Kawasaki.ReversibleTransition

/-! Marginals compatible with the transition semigroup. We use the
identity clock for the two-sided stationary process and t ↦ max 0 t
for a process with a prescribed initial law at time zero. -/
open Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B : Type} [Fintype S] [Fintype B] (J : JumpSystem S B)

structure Schedule where
  clock : ℝ → ℝ
  mono : Monotone clock
  short : ∀ s t, s ≤ t → clock t - clock s ≤ t-s
  mass : ℝ → S → ℝ
  nonneg : ∀ t x, 0 ≤ mass t x
  total : ∀ t, ∑ x, mass t x = 1
  evolve : ∀ s t, s ≤ t → ∀ f : S → ℝ,
    (∑ x, mass s x * J.P (clock t-clock s) f x) = ∑ x, mass t x * f x

variable {J}

def stationary {p : S → ℝ} (h : J.Symmetric p) (hp : ∀ x, 0 ≤ p x)
    (h1 : ∑ x, p x = 1) : J.Schedule where
  clock := id
  mono := monotone_id
  short := fun _ _ _ => le_rfl
  mass := fun _ => p
  nonneg := fun _ => hp
  total := fun _ => h1
  evolve := fun _ _ _ f => h.stationary _ f

variable [DecidableEq S] (J) (p : S → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)

def fromMass : J.Schedule where
  clock t := max 0 t
  mono _ _ h := max_le_max le_rfl h
  short s t h := by
    rcases le_total 0 s with hs|hs
    · rw [max_eq_right hs,max_eq_right (hs.trans h)]
    · rw [max_eq_left hs,sub_zero]
      exact max_le (sub_nonneg.mpr h) (by linarith)
  mass t y := ∑ x, p x*J.transition (max 0 t) x y
  nonneg _ _ := sum_nonneg fun x _ =>
    mul_nonneg (hp x) (J.transition_nonneg (le_max_left _ _) _ _)
  total t := by
    rw [sum_comm]
    simp only [← mul_sum,J.transition_sum,mul_one,h1]
  evolve s t _ f := by
    simp only [sum_mul]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl; intro x _
    simp only [mul_assoc,← mul_sum,J.transition_apply,J.chapman,add_sub_cancel]

theorem fromMass_initial (x : S) : (J.fromMass p hp h1).mass 0 x = p x := by
  simp [fromMass,transition,point,mul_ite]

end Kawasaki.JumpSystem

namespace Kawasaki

def OnPast {S : Type} (D : Finset ℝ) (t : ℝ) (H : (ℝ → S) → ℝ) : Prop :=
  ∀ w v, (∀ r ∈ D, r ≤ t → w r = v r) → H w = H v

theorem OnPast.mono {S : Type} {D E : Finset ℝ} {s t : ℝ} {H : (ℝ → S) → ℝ}
    (h : OnPast D s H) (hD : D ⊆ E) (hs : s ≤ t) : OnPast E t H :=
  fun w v e => h w v (fun r hr hle => e r (hD hr) (hle.trans hs))

namespace JumpSystem
variable {S B : Type} [Fintype S] [Fintype B] {J : JumpSystem S B} (ℓ : J.Schedule)

structure OnTimes (D : Finset ℝ) (E : ((ℝ → S) → ℝ) → ℝ) : Prop where
  marginal : ∀ t ∈ D, ∀ f : S → ℝ, E (fun w => f (w t)) = ∑ x, ℓ.mass t x*f x
  markov : ∀ s ∈ D, ∀ t ∈ D, s < t → ∀ H, OnPast D s H → ∀ f : S → ℝ,
    E (fun w => H w*f (w t)) = E (fun w => H w*J.P (ℓ.clock t-ℓ.clock s) f (w s))

variable {ℓ}
theorem OnTimes.subset {D D' : Finset ℝ} {E : ((ℝ → S) → ℝ) → ℝ}
    (h : OnTimes ℓ D E) (hD : D' ⊆ D) : OnTimes ℓ D' E where
  marginal t ht := h.marginal t (hD ht)
  markov s hs t ht hst H hH := h.markov s (hD hs) t (hD ht) hst H (hH.mono hD le_rfl)

theorem OnTimes.markov_le {D : Finset ℝ} {E : ((ℝ → S) → ℝ) → ℝ}
    (h : OnTimes ℓ D E) {s t : ℝ} (hs : s ∈ D) (ht : t ∈ D) (hst : s ≤ t)
    {H : (ℝ → S) → ℝ} (hH : OnPast D s H) (f : S → ℝ) :
    E (fun w => H w*f (w t)) = E (fun w => H w*J.P (ℓ.clock t-ℓ.clock s) f (w s)) := by
  rcases hst.eq_or_lt with rfl|hl
  · simp
  · exact h.markov s hs t ht hl H hH f

end JumpSystem
end Kawasaki
