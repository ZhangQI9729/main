import Kawasaki.AllowedJumps

/-! Unique oriented exchange marks of the auxiliary dynamics. -/
open MeasureTheory Finset
noncomputable section
namespace Kawasaki
open JumpSystem

variable {I : Type} [DecidableEq I] [Nonempty I] {σ τ : Config I} {x y : I}

def Oriented (σ τ : Config I) (p : I × I) :=
  σ p.1 = true ∧ σ p.2 = false ∧ exch p.1 p.2 σ = τ

omit [Nonempty I] in
theorem oriented_change (hx : σ x = true) (hy : σ y = false) : σ ≠ exch x y σ := by
  intro he
  have h := congrFun he x
  simp [exch,hx,hy] at h

omit [Nonempty I] in
theorem oriented_unique {p q : I × I} (hp : Oriented σ τ p) (hq : Oriented σ τ q) : p = q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  obtain ⟨hx,hy,hτ⟩ := hp
  obtain ⟨hu,hv,hσ⟩ := hq
  dsimp only at *
  have hxv : x ≠ v := fun h => by rw [h,hv] at hx; contradiction
  have hyu : y ≠ u := fun h => by rw [h,hu] at hy; contradiction
  have he := hτ.trans hσ.symm
  apply Prod.ext
  · change x = u
    by_contra hxu
    have h := congrFun he x
    simp [exch,Equiv.swap_apply_def,hxu,hxv,hx,hy] at h
  · change y = v
    by_contra hyv
    have h := congrFun he y
    simp [exch,Equiv.swap_apply_def,hyu,hyv,hx,hy] at h

open scoped Classical in
def exchangeMark (σ τ : Config I) : I × I :=
  if h : ∃ p, Oriented σ τ p then h.choose else Classical.arbitrary _

theorem exchangeMark_eq (hx : σ x = true) (hy : σ y = false) :
    exchangeMark σ (exch x y σ) = (x,y) := by
  have he : Oriented σ (exch x y σ) (x,y) := ⟨hx,hy,rfl⟩
  have hp : ∃ p, Oriented σ (exch x y σ) p := ⟨_,he⟩
  rw [exchangeMark,dif_pos hp]
  exact oriented_unique hp.choose_spec he

namespace Kac
variable [Fintype I] (k : Kac I) (β : ℝ) {Q : ℝ} (hQ : 0 ≤ Q)

theorem aux_allowed (h : (k.auxSystem β hQ).Allowed σ τ) : Oriented σ τ (exchangeMark σ τ) := by
  obtain ⟨⟨x,y⟩,hr,he⟩ := h
  have hp : σ x = true ∧ σ y = false := by
    by_contra hn
    simp [auxSystem,k.auxRate_zero β σ x y hn] at hr
  change exch x y σ = τ at he
  rw [← he,exchangeMark_eq hp.1 hp.2]
  exact ⟨hp.1,hp.2,rfl⟩

theorem aux_intensity (σ : Config I) (p : I × I) :
    (k.auxSystem β hQ).intensity exchangeMark σ p = Q*k.auxRate β σ p.1 p.2 := by
  classical
  rw [intensity,diagonal_eq _ _ (tag_self _ _)]
  trans ∑ q : I × I, if q = p then Q*k.auxRate β σ q.1 q.2 else 0
  · apply sum_congr rfl
    rintro ⟨x,y⟩ _
    by_cases h : σ x = true ∧ σ y = false
    · simp [auxSystem,tag,oriented_change h.1 h.2,exchangeMark_eq h.1 h.2,mul_ite]
    simp [auxSystem,k.auxRate_zero β σ x y h]
  simp

theorem aux_intensity_le (σ : Config I) (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2)
    (p : I × I) : (k.auxSystem β hQ).intensity exchangeMark σ p ≤ Q/(Fintype.card I*auxFloor) := by
  rw [aux_intensity]
  simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left (k.auxRate_bound β σ p.1 p.2 hβ hσ) hQ

end Kac
end Kawasaki

