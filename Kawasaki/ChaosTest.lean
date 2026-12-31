import Kawasaki.MomentSum

/-! A finite family of linear images tested by a signed sum. Different
rows may use different cutoffs and variances. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology
noncomputable section
namespace Kawasaki.Chaos
variable {ι τ Ω : Type} [Fintype ι] {u : ι → ℝ} {m p : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v B : ℝ} {X : Ω → ℝ}

def test (u : ι → ℝ) (m : ℕ) (S : Finset τ) (A : τ → ι → ℝ) (c : τ → ℝ)
    (x : ι → ℝ) := ∑ i ∈ S, c i * H m (lin (A i) x) (cov u (A i) (A i))

def gram (u : ι → ℝ) (m : ℕ) (S : Finset τ) (A : τ → ι → ℝ) (c : τ → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, c i * c j * cov u (A i) (A j) ^ m

variable (S : Finset τ) (A : τ → ι → ℝ) (c : τ → ℝ)

def coeff (i : ι) (k : τ) := c k * A k i

def crossed (u : ι → ℝ) (m : ℕ) (S : Finset τ) (A : τ → ι → ℝ) (c : τ → ℝ)
    (z : (ι → ℝ) × (ι → ℝ)) :=
  ∑ i ∈ S, c i * (lin (A i) z.2 * H m (lin (A i) z.1) (cov u (A i) (A i)))

theorem test_lp (hu : ∀ i, 0 ≤ u i) (m : ℕ) : AllLp (normalProduct u) (test u m S A c) :=
  AllLp.finset S fun _ _ =>
    (AllLp.const _).mul ((lin_lp hu _).hermite _ _)

theorem crossed_lp (hu : ∀ i, 0 ≤ u i) (m : ℕ) :
    AllLp ((normalProduct u).prod (normalProduct u)) (crossed u m S A c) := by
  have h₁ (i : τ) : AllLp ((normalProduct u).prod (normalProduct u))
      (fun z => lin (A i) z.1) :=
    fun p hp => (lin_lp hu _ p hp).comp_measurePreserving measurePreserving_fst
  have h₂ (i : τ) : AllLp ((normalProduct u).prod (normalProduct u))
      (fun z => lin (A i) z.2) :=
    fun p hp => (lin_lp hu _ p hp).comp_measurePreserving measurePreserving_snd
  exact AllLp.finset S fun i _ =>
    (AllLp.const _).mul ((h₂ i).mul ((h₁ i).hermite _ _))

theorem crossed_lin (u : ι → ℝ) (m : ℕ) (x y : ι → ℝ) :
    crossed u m S A c (x,y) = lin (fun i => test u m S A (coeff A c i) x) y := by
  unfold crossed
  conv_rhs => rw [lin]; simp only [test,Finset.sum_mul,coeff]
  rw [Finset.sum_comm (s := Finset.univ) (t := S)]
  apply Finset.sum_congr rfl
  intro i _
  rw [lin,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem gram_step (u : ι → ℝ) (m : ℕ) :
    (∑ k, gram u m S A (coeff A c k) * u k) = gram u (m+1) S A c := by
  simp only [gram,coeff,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ,← mul_assoc]
  conv_rhs => rhs; rw [cov]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem gram_double (u : ι → ℝ) (m : ℕ) :
    gram (doubled u) m S A c = 2^m * gram u m S A c := by
  simp only [gram,cov_double,mul_pow,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem gram_zero (u : ι → ℝ) : gram u 0 S A c = (∑ i ∈ S, c i)^2 := by
  simp [gram,sq,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem gram_nonneg (hu : ∀ i, 0 ≤ u i) (m : ℕ) : 0 ≤ gram u m S A c := by
  induction m generalizing c with
  | zero => rw [gram_zero]; positivity
  | succ m ih =>
    rw [← gram_step]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (ih _) (hu i))

end Kawasaki.Chaos
