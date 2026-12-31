import Kawasaki.NestedTriangle

/-! The 2^m mixed norms in the iterated martingale estimate and the two outermost norms. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Nested
variable {ι A : Type} [Fintype ι] [MeasurableSpace A] {ν : Measure A} [SFinite ν]
    {q R : ℝ} {F : ι → A → ℝ} {c : ι → ℝ} {ps : List Bool} {j : ℕ}

def choices : ℕ → Finset (List Bool)
  | 0 => {[]}
  | m+1 => (choices m).image (List.cons false) ∪ (choices m).image (List.cons true)

theorem distinct_heads (m : ℕ) :
    Disjoint ((choices m).image (List.cons false)) ((choices m).image (List.cons true)) := by
  rw [disjoint_left]
  simp

theorem count_choices (m : ℕ) : (choices m).card = 2^m := by
  induction m with
  | zero => simp [choices]
  | succ m ih =>
    rw [choices,card_union_of_disjoint (distinct_heads m),
      card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
      card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),ih,pow_succ,mul_two]

theorem mem_choices : ps ∈ choices j ↔ ps.length = j := by
  induction j generalizing ps with
  | zero => simp [choices]
  | succ j ih =>
    cases ps with
    | nil => simp [choices]
    | cons b ps => cases b <;> simp [choices,ih]

def budget (ν : Measure A) (q : ℝ) (F : ι → A → ℝ) (j : ℕ) (c : ι → ℝ) :=
  ∑ ps ∈ choices j, mixed ν q F ps c

omit [SFinite ν] in
theorem budget_nonneg (ν : Measure A) (q : ℝ) (F : ι → A → ℝ) (j : ℕ) (c : ι → ℝ) :
    0 ≤ budget ν q F j c := sum_nonneg fun _ _ => mixed_nonneg _ _ _ _ _

omit [SFinite ν] in
theorem budget_zero (ν : Measure A) (q : ℝ) (F : ι → A → ℝ) (c : ι → ℝ) :
    budget ν q F 0 c = |∑ i, c i| := by simp [budget,choices,mixed]

omit [SFinite ν] in
theorem budget_next (ν : Measure A) (q : ℝ) (F : ι → A → ℝ) (j : ℕ) (c : ι → ℝ) :
    budget ν q F (j+1) c =
    ∑ ps ∈ choices j, mixed ν q F (false :: ps) c +
    ∑ ps ∈ choices j, mixed ν q F (true :: ps) c := by
  rw [budget,choices,sum_union (distinct_heads j),
    sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
    sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]

namespace Family
variable (h : Family ν q F) (hq : 2 ≤ q)
include h hq

theorem outer (j : ℕ) (c : ι → ℝ) (b : Bool) :
    let g z := budget ν q F j (select F c z)
    MemLp g (ENNReal.ofReal (rank q b)) ν ∧
      lpNorm g (ENNReal.ofReal (rank q b)) ν ≤
        ∑ ps ∈ choices j, mixed ν q F (b :: ps) c := by
  intro g
  let f ps z := mixed ν q F ps (select F c z)
  have hi (ps) (_ : ps ∈ choices j) := h.section_lp hq ps b c
  have he : g = ∑ ps ∈ choices j, f ps := by ext; simp [g,budget,f]
  rw [he]
  refine ⟨?_,lpNorm_sum_le (f := f) hi (ENNReal.one_le_ofReal.mpr (by linarith [rank_ge hq b]))⟩
  have hu : MemLp (fun x => ∑ ps ∈ choices j, f ps x) (ENNReal.ofReal (rank q b)) ν :=
    memLp_finset_sum _ hi
  simpa only [← Finset.sum_apply] using hu

theorem outer_pair (j : ℕ) (c : ι → ℝ) :
    let g z := budget ν q F j (select F c z)
    (∀ p : ℝ, p = 2 ∨ p = q → MemLp g (ENNReal.ofReal p) ν) ∧
    lpNorm g (ENNReal.ofReal 2) ν + lpNorm g (ENNReal.ofReal q) ν ≤ budget ν q F (j+1) c := by
  intro g
  obtain ⟨h₂,hb⟩ := h.outer hq j c false
  obtain ⟨h₃,hc⟩ := h.outer hq j c true
  rw [budget_next]
  refine ⟨?_,add_le_add hb hc⟩
  rintro _ (rfl|rfl)
  · exact h₂
  exact h₃

end Family

end Kawasaki.Nested

