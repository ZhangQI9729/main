import Kawasaki.WalkDifference

/-! Fixed mean is retained in both Wick cutoffs. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology
noncomputable section
namespace Kawasaki.Chaos
variable {ι τ Ω : Type} [Fintype ι] {u : ι → ℝ} {m p : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v B : ℝ} {X : Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem abs_power (hp : 0 < p) (h : AllLp P X) :
    lpNorm X p P ^ p = ∫ x, |X x|^p ∂P := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by finiteness)
    h.integrable.aestronglyMeasurable,ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast,Real.norm_eq_abs]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun x => by positivity) hp.ne'

omit [IsProbabilityMeasure P] in
theorem combine (hp : 0 < p) (S : Finset τ) (c : τ → ℝ) {F : τ → Ω → ℝ}
    (hB : 0 ≤ B) (hl : ∀ i ∈ S, AllLp P (F i))
    (h : ∀ i ∈ S, (∫ x, F i x ^ (2*p) ∂P) ≤ B^p) :
    (∫ x, (∑ i ∈ S, c i * F i x)^(2*p) ∂P) ≤ ((∑ i ∈ S, |c i|)^2 * B)^p := by
  have hq : 0 < 2*p := by omega
  have hc (i : τ) (hi : i ∈ S) : lpNorm (F i) ((↑(2*p:ℕ)):ℝ≥0∞) P ≤ √B := by
    apply le_of_pow_le_pow_left₀ hq.ne' (sqrt_nonneg _)
    rw [abs_power hq (hl i hi),pow_mul,Real.sq_sqrt hB]
    simp_rw [(even_two_mul p).pow_abs]
    exact h i hi
  let G := fun i => c i • F i
  have hG (i : τ) (hi : i ∈ S) : AllLp P (G i) :=
    fun q hq => (hl i hi q hq).const_smul _
  have ha : AllLp P (∑ i ∈ S, G i) := by
    simpa only [← Finset.sum_apply] using AllLp.finset S hG
  have hi := abs_power hq ha
  simp only [Finset.sum_apply,G,Pi.smul_apply,smul_eq_mul,(even_two_mul p).pow_abs] at hi
  rw [← hi,← Real.sq_sqrt hB,← mul_pow,← pow_mul]
  apply pow_le_pow_left₀ lpNorm_nonneg
  rw [Finset.sum_mul]
  apply (lpNorm_sum_le (fun i h => hG i h _ (by finiteness)) (by exact_mod_cast hq)).trans
  exact Finset.sum_le_sum fun i h => by
    rw [show G i = c i • F i from rfl,lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hc i h) (abs_nonneg _)

def translation (m : ℕ) (M : ℝ) (k : ℕ) := (m.choose k : ℝ) * M^(m-k)
def translationCost (m : ℕ) (M : ℝ) :=
  (∑ k ∈ Finset.range (m+1), |translation m M k|)^2

def shiftedTest (u : ι → ℝ) (m : ℕ) (M : ℝ) (S : Finset τ) (A : τ → ι → ℝ)
    (c : τ → ℝ) (x : ι → ℝ) :=
  ∑ i ∈ S, c i * H m (M+lin (A i) x) (cov u (A i) (A i))

theorem shifted_sum (u : ι → ℝ) (m : ℕ) (M : ℝ) (S : Finset τ)
    (A : τ → ι → ℝ) (c : τ → ℝ) (x : ι → ℝ) :
    shiftedTest u m M S A c x =
      ∑ k ∈ Finset.range (m+1), translation m M k * test u k S A c x := by
  simp only [shiftedTest,test,H_shift m,Finset.mul_sum,translation]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem shifted_moment (S : Finset τ) (A : τ → ι → ℝ) (c : τ → ℝ) (M : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hp : 0 < p) (hm : m ≤ 4)
    (h : ∀ k ≤ 4, gram u k S A c ≤ B) :
    (∫ x, shiftedTest u m M S A c x ^ (2*p) ∂normalProduct u) ≤
      (translationCost m M * ((32*(p:ℝ))^4 * B))^p := by
  have hb := (gram_nonneg S A c hu 0).trans (h 0 (by norm_num))
  simp_rw [shifted_sum]
  refine combine hp _ _ (by positivity) (fun _ _ => test_lp S A c hu _) ?_
  intro k hk
  have hk' := (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hm
  apply (moment S A c hu hp hk').trans
  have ht := gram_nonneg S A c hu k
  gcongr
  · have : 1 ≤ (p:ℝ) := by exact_mod_cast hp
    linarith
  · exact h k hk'

end Kawasaki.Chaos
