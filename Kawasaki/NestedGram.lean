import Kawasaki.NestedSum

/-! The all-quadratic term is the Gram form of the tensor power. No diagonal estimate is used on this term. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Nested
variable {ι A : Type} [Fintype ι] [MeasurableSpace A] {ν : Measure A} [SFinite ν]
    {q R : ℝ} {F : ι → A → ℝ} {c : ι → ℝ} {ps : List Bool} {j : ℕ}

def flat (j : ℕ) : List Bool := List.replicate j false

theorem flat_mem (j : ℕ) : flat j ∈ choices j := mem_choices.mpr (List.length_replicate ..)

omit [SFinite ν] in
theorem lp_square {f : A → ℝ} (hm : AEStronglyMeasurable f ν) :
    lpNorm f (ENNReal.ofReal 2) ν ^ 2 = ∫ z, f z ^ 2 ∂ν := by
  rw [← JumpSystem.size_eq_lp (by norm_num) hm,pSize,← rpow_two,
    rpow_inv_rpow (integral_nonneg fun _ => by positivity) (by norm_num)]
  simp only [rpow_two,sq_abs]

namespace Family
variable (h : Family ν q F)
include h

omit [Fintype ι] [SFinite ν] in
theorem square (i : ι) : MemLp (F i) 2 ν := by
  simpa [rank] using h.lp i false

theorem tensor (hq : 2 ≤ q) (j : ℕ) (c : ι → ℝ) :
    mixed ν q F (flat j) c ^ 2 =
      ∑ i, ∑ k, c i * c k * (∫ z, F i z * F k z ∂ν)^j := by
  induction j generalizing c with
  | zero =>
    simp only [flat,List.replicate_zero,mixed,sq_abs,pow_zero,mul_one]
    rw [sq,sum_mul_sum]
  | succ j ih =>
    rw [show flat (j+1) = false :: flat j from List.replicate_succ,mixed,
      show rank q false = 2 from rfl,lp_square (h.section_lp hq _ false _).aestronglyMeasurable]
    let G (i k : ι) (z : A) :=
      c i * c k * (∫ y, F i y * F k y ∂ν)^j * (F i z * F k z)
    have hi (i : ι) (k : ι) (_ : k ∈ univ) : Integrable (G i k) ν :=
      ((h.square i).integrable_mul (h.square k)).const_mul _
    have he (z) : mixed ν q F (flat j) (select F c z) ^ 2 = ∑ i, ∑ k, G i k z := by
      rw [ih]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      unfold select G
      ring
    simp_rw [he]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (hi i))]
    apply sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (hi i)]
    apply sum_congr rfl
    intro k _
    unfold G
    rw [integral_const_mul,pow_succ,mul_assoc]

end Family

omit [SFinite ν] in
theorem remainder (ν : Measure A) (q : ℝ) (F : ι → A → ℝ) (j : ℕ) (c : ι → ℝ)
    (hR : 0 ≤ R) (hb : ∀ ps, ps.length = j → true ∈ ps → mixed ν q F ps c ≤ R) :
    budget ν q F j c ≤ mixed ν q F (flat j) c + 2^j*R := by
  let s := (choices j).erase (flat j)
  rw [budget,← sum_erase_add _ _ (flat_mem j),add_comm]
  apply add_le_add le_rfl
  refine le_trans (b := ∑ _ps ∈ s, R) (sum_le_sum fun ps hs => hb ps
    (mem_choices.mp (mem_of_mem_erase hs)) ?_) ?_
  · by_contra hh
    have hl := mem_choices.mp (mem_of_mem_erase hs)
    exact (mem_erase.mp hs).1 (by
      rw [flat,← hl]
      apply (List.eq_replicate_iff.mpr ⟨rfl,?_⟩)
      intro b hb'
      cases b
      · rfl
      exact (hh hb').elim)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    (card_le_card (erase_subset (flat j) (choices j))).trans_eq (count_choices j)) hR

end Kawasaki.Nested

