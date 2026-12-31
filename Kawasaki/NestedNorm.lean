import Kawasaki.RowMaximumLp

/-! Successive norms of a finite sum of products. A list specifies the outer exponent first, false for 2 and true for q. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Nested
variable {ι A : Type} [Fintype ι] [MeasurableSpace A] {ν : Measure A} [SFinite ν]
    {q R : ℝ} {F : ι → A → ℝ} {c : ι → ℝ} {ps : List Bool} {j : ℕ}

def rank (q : ℝ) (b : Bool) := if b then q else 2

theorem rank_cases (q : ℝ) (b : Bool) : rank q b = 2 ∨ rank q b = q := by
  cases b <;> simp [rank]

theorem rank_ge (hq : 2 ≤ q) (b : Bool) : 2 ≤ rank q b := by
  rcases rank_cases q b with he|he <;> rw [he]
  exact hq

def select (F : ι → A → ℝ) (c : ι → ℝ) (z : A) (i : ι) := c i * F i z

def mixed (ν : Measure A) (q : ℝ) (F : ι → A → ℝ) : List Bool → (ι → ℝ) → ℝ
  | [], c => |∑ i, c i|
  | b :: ps, c =>
      lpNorm (fun z => mixed ν q F ps (select F c z)) (ENNReal.ofReal (rank q b)) ν

def product (ν : Measure A) (q : ℝ) (f : A → ℝ) : List Bool → ℝ
  | [] => 1
  | b :: ps => lpNorm f (ENNReal.ofReal (rank q b)) ν * product ν q f ps

omit [SFinite ν] in
theorem mixed_nonneg (ν : Measure A) (q : ℝ) (F : ι → A → ℝ) (ps : List Bool) (c : ι → ℝ) :
    0 ≤ mixed ν q F ps c := by
  cases ps
  · exact abs_nonneg _
  exact lpNorm_nonneg

omit [SFinite ν] in
theorem product_nonneg (ν : Measure A) (q : ℝ) (f : A → ℝ) (ps : List Bool) :
    0 ≤ product ν q f ps := by
  induction ps with
  | nil => exact zero_le_one
  | cons b ps ih => exact mul_nonneg lpNorm_nonneg ih

omit [Fintype ι] in
theorem select_measurable (hf : ∀ i, Measurable (F i)) (c : ι → ℝ) :
    Measurable (select F c) :=
  measurable_pi_lambda _ fun i => measurable_const.mul (hf i)

theorem mixed_measurable (hq : 2 ≤ q) (hf : ∀ i, Measurable (F i)) (ps : List Bool) :
    Measurable (mixed ν q F ps) := by
  induction ps with
  | nil =>
    exact (continuous_finset_sum _ (fun i _ => continuous_apply i)).abs.measurable
  | cons b ps ih =>
    let p := rank q b
    have hp : 0 < p := lt_of_lt_of_le (by norm_num) (rank_ge hq _)
    let f := fun z : (ι → ℝ) × A => mixed ν q F ps (select F z.1 z.2)
    have hm : Measurable f := ih.comp (measurable_pi_lambda _ fun i =>
      ((measurable_pi_apply i).comp measurable_fst).mul ((hf i).comp measurable_snd))
    have he : mixed ν q F (b :: ps) = fun c => (∫ x, |f (c,x)|^p ∂ν)^p⁻¹ := by
      funext c
      exact (JumpSystem.size_eq_lp hp
        (ih.comp (select_measurable hf c)).aestronglyMeasurable).symm
    rw [he]
    exact ((hm.abs.pow_const p).stronglyMeasurable.integral_prod_right'
      (ν := ν)).measurable.pow_const _

end Kawasaki.Nested

