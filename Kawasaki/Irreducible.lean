import Kawasaki.Grid
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fintype

/-! §1. Communication classes of the actual nearest-neighbor graph on the odd torus. -/
open Equiv Relation
noncomputable section
namespace Kawasaki

theorem sector_permutation {I : Type*} [Fintype I] {σ τ : Config I}
    (h : mag σ = mag τ) : ∃ p : Perm I, σ ∘ p = τ := by
  rw [mag_count, mag_count] at h
  have hc : Fintype.card {x // τ x = true} = Fintype.card {x // σ x = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    omega
  let e := Fintype.equivOfCardEq hc
  refine ⟨e.extendSubtype, funext fun x => ?_⟩
  by_cases hx : τ x = true
  · exact (e.extendSubtype_mem x hx).trans hx.symm
  · exact (Bool.eq_false_iff.mpr (e.extendSubtype_not_mem x hx)).trans
      (Bool.eq_false_iff.mpr hx).symm

variable {N : ℕ}

private def reachablePerm {I : Type*} (R : Config I → Config I → Prop) :
    Submonoid (Perm I) where
  carrier := {p | ∀ σ, ReflTransGen R σ (σ ∘ p)}
  one_mem' := fun _ => .refl
  mul_mem' := fun hp hq σ => (hp σ).trans (hq _)

theorem nearest_permutations (M : Submonoid (Perm (Grid N)))
    (h : ∀ x a, swap x (x + axes N a) ∈ M) (p : Perm (Grid N)) : p ∈ M := by
  have hl (x : Grid N) (a : Fin 2) (n : ℕ) :
      swap x (x + n • axes N a) ∈ M := by
    induction n with
    | zero => rw [zero_smul, add_zero, swap_self]; exact M.one_mem
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc]
      exact SubmonoidClass.swap_mem_trans M ih (h _ a)
  have hs (x y : Grid N) : swap x y ∈ M := by
    let z : Grid N := (y.1, x.2)
    have h1 : x + (y.1 - x.1).val • axes N 0 = z := by
      ext <;> simp [z, axes, nsmul_eq_mul]
    have h2 : z + (y.2 - x.2).val • axes N 1 = y := by
      ext <;> simp [z, axes, nsmul_eq_mul]
    exact SubmonoidClass.swap_mem_trans M (h1 ▸ hl x 0 (y.1 - x.1).val)
      (h2 ▸ hl z 1 (y.2 - x.2).val)
  exact Perm.swap_induction_on p M.one_mem (fun _ x y _ ih => M.mul_mem (hs x y) ih)

namespace Kac
variable (k : Kac (Grid N)) (β α : ℝ)

/-- Only genuine changes of state at positive accelerated rates count as jumps. -/
def Jump (σ τ : Config (Grid N)) : Prop :=
  ∃ x a, σ ≠ τ ∧ τ = exch x (x + axes N a) σ ∧ 0 < k.rate β x (x + axes N a) σ / α

theorem communicates_iff (hα : 0 < α) (σ τ : Config (Grid N)) :
    ReflTransGen (k.Jump β α) σ τ ↔ mag σ = mag τ := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨x,a,_,rfl,_⟩ := h
      rw [mag_exch, ih]
  intro hm
  obtain ⟨p, rfl⟩ := sector_permutation hm
  suffices p ∈ reachablePerm (k.Jump β α) by
    change ∀ ρ, ReflTransGen (k.Jump β α) ρ (ρ ∘ p) at this
    exact this σ
  apply nearest_permutations
  intro x a
  change ∀ ρ, ReflTransGen (k.Jump β α) ρ (exch x (x + axes N a) ρ)
  intro ρ
  by_cases he : ρ = exch x (x + axes N a) ρ
  · rw [← he]
  exact .single ⟨x, a, he, rfl, div_pos
    (lt_of_lt_of_le (by positivity) (k.rate_bounds β x (x + axes N a) ρ).1) hα⟩

end Kac
end Kawasaki

