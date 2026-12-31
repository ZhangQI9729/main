import Kawasaki.SitePolynomial

/-! Polynomial bounds for weighted sums, powers and Hermite fields. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh
variable {N d e p : ℕ} {A B T R : ℝ} {ι : Type} [Fintype ι]
    {F G : (Grid N → ℝ) → ℝ}

namespace Expansion

omit [Fintype ι] in
theorem sum {f : ι → (Grid N → ℝ) → ℝ} (s : Finset ι) {a : ι → ℝ}
    (h : ∀ i ∈ s, Expansion (f i) d (a i)) :
    Expansion (fun y => ∑ i ∈ s, f i y) d (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact (const N 0).mono (Nat.zero_le _) (by simp)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem weighted (hA : 0 ≤ A) {f : ι → (Grid N → ℝ) → ℝ} {u : ι → ℝ} (h : ∀ i, Expansion (f i) d A)
    (hu : ∑ i, |u i| ≤ B) : Expansion (fun y => ∑ i, u i * f i y) d (B*A) := by
  have he := sum univ (fun i _ => (h i).scale (u i))
  refine he.mono le_rfl ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hu hA

theorem hermite (h : Expansion F 1 A) (hA : 1 ≤ R) (hR : A+3*|T| ≤ R)
    (hp : p ≤ 3) : Expansion (fun y => H p (F y) T) p (R^p) := by
  have hr := zero_lt_one.trans_le hA
  have ha := h.nonneg
  have ht := abs_nonneg T
  have hl : A ≤ R := by linarith
  induction p using Nat.twoStepInduction with
  | zero => simpa using const N 1
  | one => simpa using h.mono le_rfl hl
  | more p ih ih' =>
    have h₁ := h.mul (ih' (by omega))
    have h₂ := (ih (by omega)).scale ((p+1:ℝ)*T)
    have h₃ := (h₁.mono (by omega : 1+(p+1) ≤ p+2) le_rfl).sub
      (h₂.mono (by omega : p ≤ p+2) le_rfl)
    apply h₃.mono le_rfl
    rw [abs_mul,abs_of_pos (by positivity : 0 < (p:ℝ)+1),pow_succ' R (p+1)]
    have he : (p:ℝ)+1 ≤ 3 := by exact_mod_cast (by omega : p+1 ≤ 3)
    have hx := mul_le_mul (mul_le_mul_of_nonneg_right he ht)
      (pow_le_pow_right₀ hA p.le_succ) (pow_nonneg hr.le p) (by positivity)
    rw [Nat.succ_eq_add_one] at hx
    linarith [mul_le_mul_of_nonneg_right hR (pow_nonneg hr.le (p+1))]

end Expansion

section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Grid N → ℝ}

theorem Monomial.allLp (h : ∀ i, AllLp μ (fun w => Y w i)) (g : Monomial N) :
    AllLp μ (fun w => g.eval (Y w)) := by
  classical
  suffices ∀ s : Finset g.index, AllLp μ (fun w => ∏ i ∈ s, Y w (g.site i)) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact AllLp.const _
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h _).mul ih

theorem Expansion.allLp (h : ∀ i, AllLp μ (fun w => Y w i)) (hf : Expansion F d A) :
    AllLp μ (fun w => F (Y w)) := by
  obtain ⟨τ,t,b,g,_,_,he⟩ := hf
  simp_rw [he]
  exact AllLp.finset _ fun _ _ => (AllLp.const _).mul (Monomial.allLp h _)

end
end Kawasaki.Auxiliary
