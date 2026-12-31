import Kawasaki.NestedNorm

/-! The mixed-norm triangle estimate for sums of tensor products, including integrability of each outer section. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Nested
variable {ι A : Type} [Fintype ι] [MeasurableSpace A] {ν : Measure A} [SFinite ν]
    {q R : ℝ} {F : ι → A → ℝ} {c : ι → ℝ} {ps : List Bool} {j : ℕ}

structure Family (ν : Measure A) (q : ℝ) (F : ι → A → ℝ) : Prop where
  meas : ∀ i, Measurable (F i)
  lp : ∀ i b, MemLp (F i) (ENNReal.ofReal (rank q b)) ν

namespace Family
variable (h : Family ν q F) (hq : 2 ≤ q)
include h hq

theorem step (ps : List Bool)
    (ht : ∀ c, mixed ν q F ps c ≤ ∑ i, |c i| * product ν q (F i) ps)
    (b : Bool) (c : ι → ℝ) :
    MemLp (fun z => mixed ν q F ps (select F c z)) (ENNReal.ofReal (rank q b)) ν ∧
    mixed ν q F (b :: ps) c ≤ ∑ i, |c i| * product ν q (F i) (b :: ps) := by
  let G (i : ι) := (|c i| * product ν q (F i) ps) • (fun z => ‖F i z‖)
  let f (z) := mixed ν q F ps (select F c z)
  have hp : 1 ≤ ENNReal.ofReal (rank q b) :=
    ENNReal.one_le_ofReal.mpr (by linarith [rank_ge hq b])
  have hg (i) (_ : i ∈ univ) : MemLp (G i) (ENNReal.ofReal (rank q b)) ν :=
    (h.lp i b).norm.const_smul _
  have he (z) : |f z| ≤ (∑ i, G i) z := by
    rw [abs_of_nonneg (mixed_nonneg ν q F _ _),sum_apply]
    apply (ht (select F c z)).trans_eq
    apply sum_congr rfl
    intro i _
    simp only [select,abs_mul,G,Pi.smul_apply,smul_eq_mul,norm_eq_abs]
    ring
  have hm : AEStronglyMeasurable f ν :=
    ((mixed_measurable hq h.meas ps).comp (select_measurable h.meas c)).aestronglyMeasurable
  have hi : MemLp (∑ i, G i) (ENNReal.ofReal (rank q b)) ν := by
    simpa only [← Finset.sum_apply] using memLp_finset_sum _ hg
  obtain ⟨hv,hl⟩ := past_dominate hi hm (ae_of_all _ he)
  refine ⟨hv,hl.trans ((lpNorm_sum_le hg hp).trans_eq ?_)⟩
  apply sum_congr rfl
  intro i _
  unfold G
  rw [lpNorm_const_smul,coe_nnnorm,norm_eq_abs,
    abs_of_nonneg (mul_nonneg (abs_nonneg _) (product_nonneg _ _ _ _)),
    lpNorm_norm (h.lp i b).aestronglyMeasurable,product]
  ring

theorem triangle (ps : List Bool) (c : ι → ℝ) :
    mixed ν q F ps c ≤ ∑ i, |c i| * product ν q (F i) ps := by
  induction ps generalizing c with
  | nil => simpa only [mixed,product,mul_one] using abs_sum_le_sum_abs c univ
  | cons b ps ih => exact (h.step hq ps ih b c).2

theorem section_lp (ps : List Bool) (b : Bool) (c : ι → ℝ) :
    MemLp (fun z => mixed ν q F ps (select F c z)) (ENNReal.ofReal (rank q b)) ν :=
  (h.step hq ps (h.triangle hq ps) b c).1

end Family

end Kawasaki.Nested

