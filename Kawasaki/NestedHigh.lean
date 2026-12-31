import Kawasaki.NestedGram

/-! An exponent q in any tensor position yields the full small-jump factor. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Nested
variable {ι A : Type} [Fintype ι] [MeasurableSpace A] {ν : Measure A} [SFinite ν]
    {q R : ℝ} {F : ι → A → ℝ} {c : ι → ℝ} {ps : List Bool} {j : ℕ}

omit [SFinite ν] in
theorem product_cap {f : A → ℝ} (hR : 0 ≤ R) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ b, lpNorm f (ENNReal.ofReal (rank q b)) ν ≤ R)
    (hh : lpNorm f (ENNReal.ofReal q) ν ≤ L*R) (ps : List Bool) :
    product ν q f ps ≤ R^ps.length ∧
    (true ∈ ps → product ν q f ps ≤ L*R^ps.length) := by
  induction ps with
  | nil => simp [product]
  | cons b ps ih =>
    rw [product,List.length_cons,pow_succ']
    refine ⟨mul_le_mul (h _) ih.1 (product_nonneg _ _ _ _) hR,fun hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl|hb
    · rw [← mul_assoc]
      exact mul_le_mul hh ih.1 (product_nonneg _ _ _ _) (mul_nonneg hL hR)
    rw [mul_left_comm]
    exact mul_le_mul (h _) (ih.2 hb) (product_nonneg _ _ _ _) hR

theorem Family.high (h : Family ν q F) (hq : 2 ≤ q) (hR : 0 ≤ R)
    {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ i b, lpNorm (F i) (ENNReal.ofReal (rank q b)) ν ≤ R)
    (hh : ∀ i, lpNorm (F i) (ENNReal.ofReal q) ν ≤ L*R) (c : ι → ℝ)
    (hp : true ∈ ps) :
    mixed ν q F ps c ≤ (∑ i, |c i|) * (L * R^ps.length) := by
  apply (h.triangle hq ps c).trans
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((product_cap hR hL (hc i) (hh i) ps).2 hp) (abs_nonneg _)

theorem Family.separate (h : Family ν q F) (hq : 2 ≤ q) (hR : 0 ≤ R)
    {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ i b, lpNorm (F i) (ENNReal.ofReal (rank q b)) ν ≤ R)
    (hh : ∀ i, lpNorm (F i) (ENNReal.ofReal q) ν ≤ L*R) (j : ℕ) (c : ι → ℝ) :
    budget ν q F j c ≤ mixed ν q F (flat j) c +
      2^j * ((∑ i, |c i|) * (L * R^j)) := by
  apply remainder ν q F j c (mul_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity))
  intro ps hs hp
  simpa only [hs] using h.high hq hR hL hc hh c hp

end Kawasaki.Nested

