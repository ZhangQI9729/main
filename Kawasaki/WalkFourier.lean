import Kawasaki.SpectralWalk

/-! The nonnegative walk equals the double sum of powers of the
translation-invariant covariance kernel against a real test row. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Chaos
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}

def symbol (g : Grid N → ℝ) (t : Grid N) : ℂ := ∑ x, (g x:ℂ) * mode t x
def intensity (g : Grid N → ℝ) (t : Grid N) := ‖symbol g t‖^2

theorem symbol_neg (g : Grid N → ℝ) (t : Grid N) : symbol g (-t) = conj (symbol g t) := by
  simp [symbol,map_sum]

theorem intensity_nonneg (g : Grid N → ℝ) (t : Grid N) : 0 ≤ intensity g t := sq_nonneg _

theorem intensity_sum (g : Grid N → ℝ) (t : Grid N) :
    (intensity g t:ℂ) = ∑ x, ∑ y, ((g x:ℂ) * g y) * mode t (x-y) := by
  rw [intensity,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,symbol,map_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [map_mul,Complex.conj_ofReal,mode_sub]; ring

theorem walk_fourier (w g : Grid N → ℝ) (m : ℕ) (t : Grid N) :
    (walk w (intensity g) m t:ℂ) =
      ∑ x, ∑ y, ((g x:ℂ)*g y) * mode t (x-y) * (symbol w (x-y))^m := by
  induction m generalizing t with
  | zero => simp [walk,intensity_sum]
  | succ m ih =>
    rw [walk,Complex.ofReal_sum]
    simp only [Complex.ofReal_mul,ih,mode_add_left,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [pow_succ,← mul_assoc]
    conv_rhs => rhs; rw [symbol]
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [mode_symm (x-y)]
    ring

theorem tested_eq {ι : Type} [Fintype ι] {u : ι → ℝ}
    {A B : Grid N → ι → ℝ} (g : Grid N → ℝ) (m : ℕ)
    (h : ∀ x y, (cov u (A x) (B y) : ℂ) = symbol w (x-y)) :
    (∑ x, ∑ y, g x * g y * cov u (A x) (B y)^m) = walk w (intensity g) m 0 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,h,walk_fourier,
    mode_zero_left,mul_one]

end Kawasaki.Chaos
