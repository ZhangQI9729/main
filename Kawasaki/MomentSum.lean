import Kawasaki.HermiteCopy
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Real moment form of the triangle inequality, with zero summands
and arbitrary finite nonnegative weights allowed. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology
noncomputable section
namespace Kawasaki.Chaos
variable {ι τ Ω : Type} [Fintype ι] {u : ι → ℝ} {m p : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v B : ℝ} {X : Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem lp_power (hp : 0 < p) (h : AllLp P X) (hn : ∀ x, 0 ≤ X x) :
    lpNorm X p P ^ p = ∫ x, (X x)^p ∂P := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by finiteness)
    h.integrable.aestronglyMeasurable,ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (hn _)]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun x => pow_nonneg (hn x) p) hp.ne'

theorem moment_sum (hp : 0 < p) (S : Finset τ) {F : τ → Ω → ℝ} {w b : τ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, AllLp P (F i)) (h : ∀ i, (∫ x, F i x ^ (2*p) ∂P) ≤ b i ^ p) :
    (∫ x, (∑ i ∈ S, F i x ^ 2 * w i)^p ∂P) ≤ (∑ i ∈ S, b i*w i)^p := by
  let g (i : τ) (x : Ω) := F i x^2
  have hg (i : τ) : AllLp P (g i) := (hl i).npow 2
  have hc (i : τ) : lpNorm (g i) p P ≤ b i := by
    apply le_of_pow_le_pow_left₀ hp.ne' (hb i)
    rw [lp_power hp (hg i) (fun x => sq_nonneg _)]
    simpa only [g,← pow_mul] using h i
  let G := fun i => w i • g i
  have hG (i : τ) : AllLp P (G i) := fun q hq => (hg i q hq).const_smul _
  have he : (∑ i ∈ S, G i) = fun x => ∑ i ∈ S, F i x ^ 2 * w i := by
    ext x; simp [G,g,Finset.sum_apply,mul_comm]
  have ha : AllLp P (∑ i ∈ S, G i) := by
    simpa only [← Finset.sum_apply] using AllLp.finset S (fun i _ => hG i)
  have hn : ∀ x, 0 ≤ (∑ i ∈ S, G i) x := by
    rw [he]; exact fun _ => Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hw i)
  have ht := lpNorm_sum_le (s := S) (p := (p:ℝ≥0∞)) (fun i _ => hG i _ (by finiteness))
    (by exact_mod_cast hp)
  have hi := lp_power hp ha hn
  rw [he] at hi
  rw [← hi,← he]
  apply pow_le_pow_left₀ lpNorm_nonneg _ p
  apply ht.trans
  apply Finset.sum_le_sum
  intro i _
  rw [show G i = w i • g i from rfl,lpNorm_const_smul,
    coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (hw i),mul_comm (b i)]
  exact mul_le_mul_of_nonneg_left (hc i) (hw i)

theorem jensen (h : AllLp P X) (p : ℕ) :
    (∫ x, X x ∂P) ^ (2*p) ≤ ∫ x, X x ^ (2*p) ∂P :=
  (even_two_mul p).convexOn_pow.map_integral_le (by fun_prop) isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) h.integrable (h.npow _).integrable

end Kawasaki.Chaos
