import Kawasaki.SiteProduct

/-! Keeping both degree and the sum of absolute coefficients in
finite polynomial expansions in the site variables. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh
variable {N d e p : ℕ} {A B T R : ℝ} {ι : Type} [Fintype ι]
    {F G : (Grid N → ℝ) → ℝ}

structure Monomial (N : ℕ) where
  index : Type
  [fin : Fintype index]
  site : index → Grid N

attribute [instance] Monomial.fin

def Monomial.eval (g : Monomial N) (y : Grid N → ℝ) := ∏ i, y (g.site i)

def Monomial.times (g k : Monomial N) : Monomial N where
  index := g.index ⊕ k.index
  site := Sum.elim g.site k.site

theorem Monomial.times_eval (g k : Monomial N) (y : Grid N → ℝ) :
    (g.times k).eval y = g.eval y*k.eval y := by
  simp [times,eval,Fintype.prod_sum_type]

def Expansion (F : (Grid N → ℝ) → ℝ) (d : ℕ) (A : ℝ) :=
  ∃ (τ : Type) (_ : Fintype τ) (b : τ → ℝ) (g : τ → Monomial N),
    (∀ i, Fintype.card (g i).index ≤ d) ∧
    (∑ i, |b i|) ≤ A ∧ ∀ y, F y = ∑ i, b i * (g i).eval y

namespace Expansion

theorem nonneg (h : Expansion F d A) : 0 ≤ A := by
  obtain ⟨_,_,_,_,_,hb,_⟩ := h
  exact (sum_nonneg fun _ _ => abs_nonneg _).trans hb

theorem mono (h : Expansion F d A) (hd : d ≤ e) (hA : A ≤ B) : Expansion F e B := by
  obtain ⟨τ,t,b,g,hg,hb,hf⟩ := h
  exact ⟨τ,t,b,g,fun i => (hg i).trans hd,hb.trans hA,hf⟩

theorem const (N : ℕ) (a : ℝ) : Expansion (N := N) (fun _ => a) 0 |a| := by
  let g : Monomial N := {index := Empty, site := Empty.elim}
  exact ⟨Unit,inferInstance,fun _ => a,fun _ => g,by simp [g],by simp,
    by simp [g,Monomial.eval]⟩

theorem row (u : Grid N → ℝ) : Expansion (Chaos.evaluate u) 1 (mass u) := by
  let g (i : Grid N) : Monomial N := {index := Unit,site := fun _ => i}
  exact ⟨Grid N,inferInstance,u,g,by simp [g],le_rfl,by simp [g,Monomial.eval,Chaos.evaluate]⟩

theorem add (hf : Expansion F d A) (hg : Expansion G d B) :
    Expansion (fun y => F y+G y) d (A+B) := by
  obtain ⟨τ,t,b,g,hd,hb,hf⟩ := hf
  obtain ⟨κ,k,c,h,he,hc,hg⟩ := hg
  refine ⟨τ ⊕ κ,inferInstance,Sum.elim b c,Sum.elim g h,?_,?_,?_⟩
  · rintro (i|i)
    · exact hd _
    · exact he _
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using add_le_add hb hc
  · intro y
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hf,hg]

theorem mul (hf : Expansion F d A) (hg : Expansion G e B) :
    Expansion (fun y => F y*G y) (d+e) (A*B) := by
  have hA := hf.nonneg
  obtain ⟨τ,t,b,g,hd,hb,hf⟩ := hf
  obtain ⟨κ,k,c,h,he,hc,hg⟩ := hg
  refine ⟨τ × κ,inferInstance,fun z => b z.1*c z.2,
    fun z => (g z.1).times (h z.2),?_,?_,?_⟩
  · intro z
    simpa only [Monomial.times,Fintype.card_sum] using Nat.add_le_add (hd z.1) (he z.2)
  · simp only [Fintype.sum_prod_type,abs_mul,← mul_sum,← sum_mul]
    exact mul_le_mul hb hc (sum_nonneg fun _ _ => abs_nonneg _) hA
  · intro y
    simp only [hf,hg,Fintype.sum_prod_type,sum_mul,mul_sum,Monomial.times_eval]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem pow (hf : Expansion F d A) (p : ℕ) :
    Expansion (fun y => F y^p) (d*p) (A^p) := by
  induction p with
  | zero => simpa using const N 1
  | succ p ih => simp only [Nat.mul_succ,pow_succ]; exact ih.mul hf

theorem scale (hf : Expansion F d A) (b : ℝ) :
    Expansion (fun y => b*F y) d (|b| * A) := by
  simpa only [zero_add] using (const N b).mul hf

theorem sub (hf : Expansion F d A) (hg : Expansion G d B) :
    Expansion (fun y => F y-G y) d (A+B) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

end Expansion
end Kawasaki.Auxiliary
