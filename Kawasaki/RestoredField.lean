import Kawasaki.Average

/-! §5, l:ann, Step 2. Restored-field finite differences and the cost of
transferring the interpolation estimate back to the corrected bond. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {N : ℕ} {F : Plane → ℝ} {γ B R : ℝ} {K : Kac (Grid N)}

def fullField (F : Plane → ℝ) (γ : ℝ) (σ : Config (Grid N)) :=
  avg (restored F γ) (spin σ)

theorem Kac.Sampled.fullField_eq (hk : K.Sampled F γ) (σ : Config (Grid N)) (x : Grid N) :
    fullField F γ σ x = K.field σ x + (γ^2/puncturedMass N γ F*F 0)*spin σ x := by
  rw [Kac.field, K.apply_avg hk.invariant]
  simp [fullField, avg, restored_eq, hk.row, add_mul, sum_add_distrib, ite_mul]

theorem diagonal_bound (hm : 1/2 ≤ puncturedMass N γ F) (hB : ∀ x, |F x| ≤ B) :
    |γ^2/puncturedMass N γ F*F 0| ≤ 2*B*γ^2 := by
  have hp : 0 < puncturedMass N γ F := by linarith
  have hq : γ^2 / puncturedMass N γ F ≤ 2*γ^2 := by
    rw [div_le_iff₀ hp]; nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg γ)]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ^2/puncturedMass N γ F)]
  exact (mul_le_mul hq (hB 0) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem Kac.Sampled.fullField_le (hk : K.Sampled F γ)
    (hm : 1/2 ≤ puncturedMass N γ F) (hB : ∀ x, |F x| ≤ B)
    (σ : Config (Grid N)) (x : Grid N) :
    |fullField F γ σ x| ≤ K.maxField σ + 2*B*γ^2 := by
  rw [hk.fullField_eq]
  refine (abs_add_le _ _).trans (add_le_add (K.maxField_ge σ x) ?_)
  rw [abs_mul, spin_abs, mul_one]
  exact diagonal_bound hm hB

theorem fullField_high {C : ℝ} {v : Grid N} {m : ℕ}
    (h : ∑ z : Grid N, |forward v (restored F γ) m z| ≤ C)
    (σ : Config (Grid N)) (x : Grid N) :
    |forward v (fullField F γ σ) m x| ≤ C := by
  rw [fullField, forward_avg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact (avg_bound _ (fun y => (spin_abs σ y).le) _).trans (by rwa [mul_one])

theorem Kac.Sampled.corrected_le (hk : K.Sampled F γ)
    (hm : 1/2 ≤ puncturedMass N γ F) (hB : ∀ x, |F x| ≤ B)
    (σ : Config (Grid N)) (x v : Grid N) :
    |K.corrected σ x (x+v)| ≤ |delta v (fullField F γ σ) x| + 8*B*γ^2 := by
  have he : K.corrected σ x (x+v) = -delta v (fullField F γ σ) x +
      (K.K x (x+v)-γ^2/puncturedMass N γ F*F 0)*(spin σ x-spin σ (x+v)) := by
    rw [delta, hk.fullField_eq, hk.fullField_eq, Kac.corrected]; ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (abs_neg _).le ?_)
  rw [abs_mul]
  have hq : |K.K x (x+v)| ≤ 2*B*γ^2 := by
    rw [abs_of_nonneg (K.nonneg _ _), hk]
    exact sampled_bound _ hB hm
  have hd := (abs_sub _ _).trans (add_le_add hq (diagonal_bound hm hB))
  exact (mul_le_mul hd (spin_diff_le σ _ _) (abs_nonneg _) ((abs_nonneg _).trans hd)).trans_eq
    (by ring)

end Kawasaki
