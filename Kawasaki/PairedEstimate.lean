import Kawasaki.ChaosTranslate

/-! A two-cutoff estimate stated in terms of row symbols, total
spectral mass and sup norm of the change in covariance. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Chaos
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}

variable {ι : Type} [Fintype ι] {u : ι → ℝ} {g a b c : Grid N → ℝ}
    {A A' : Grid N → ι → ℝ}

def sampledPower (u : ι → ℝ) (A : Grid N → ι → ℝ) (M : ℝ) (m : ℕ)
    (z : ι → ℝ) (x : Grid N) := H m (M + lin (A x) z) (cov u (A x) (A x))

def evaluate (g f : Grid N → ℝ) := ∑ x, g x * f x

theorem signed_eq (u : ι → ℝ) (A A' : Grid N → ι → ℝ)
    (M : ℝ) (m : ℕ) (g : Grid N → ℝ) (z : ι → ℝ) :
    shiftedTest u m M univ (pairRows A A') (signed g) z =
      evaluate g (sampledPower u A M m z - sampledPower u A' M m z) := by
  rw [shiftedTest,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Bool.false_eq_true,if_false,if_true,pairRows,signed,evaluate,sampledPower,
    Pi.sub_apply,mul_add,sum_add_distrib,mul_neg,neg_mul,sum_neg_distrib,sub_eq_add_neg]

def loss (M : ℝ) (m : ℕ) (W : ℝ) := translationCost m M * (32^4 * (8*W^4))

theorem loss_nonneg (M : ℝ) (m : ℕ) (W : ℝ) : 0 ≤ loss M m W := by
  unfold loss translationCost
  positivity

theorem Compatible.moment (h : Compatible u A A' a b c W D)
    (hu : ∀ i, 0 ≤ u i) (M : ℝ) (hp : 0 < p) (hm : m ≤ 4)
    (h₁ : ∀ i, intensity g i ≤ 1) (h₂ : ∑ i, intensity g i ≤ L) :
    (∫ z, evaluate g (sampledPower u A M m z - sampledPower u A' M m z)^(2*p)
      ∂normalProduct u) ≤
      (loss M m W * (p:ℝ)^4 * min 1 (D*L))^p := by
  have hh := shifted_moment _ _ _ M hu hp hm (fun _ => h.estimate h₁ h₂)
  simp only [signed_eq] at hh
  refine hh.trans_eq ?_
  congr 1
  unfold loss
  ring

end Kawasaki.Chaos
