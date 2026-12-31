import Kawasaki.RotationDerivative

/-! The rotation weight has dimension-free L¹ control by the square
root of the weighted relative Fisher information of the selected modes. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Chaos
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u r θ : ι → ℝ} {X : Ω → ι → ℝ} {g : ι → Ω → ℝ} {i : ι} {t : ℝ}

def rotationCost (P : Measure Ω) (u r : ι → ℝ) (g : ι → Ω → ℝ) :=
  ∑ i, r i ^ 2 * (u i * ∫ z, g i z ^ 2 ∂P)

omit [MeasurableSpace Ω] in
theorem rotation_second (hu : ∀ i, 0 ≤ u i) (g : ι → Ω → ℝ) (r : ι → ℝ) (x : Ω) :
    (∫ y, rotationWeight g r (x,y) ^ 2 ∂normalProduct u) =
      ∑ i, r i^2 * (u i * g i x^2) := by
  let a (i : ι) := r i*g i x
  have he := gauss_pair (lin_law hu a) (cov_self hu a) 0
  simp only [zero_add,Nat.cast_zero,one_mul,pow_zero,integral_const,probReal_univ,
    one_smul,mul_one] at he
  refine he.trans ?_
  exact Finset.sum_congr rfl fun i _ => by dsimp only [a]; ring

variable (h : Stein P X u g)
include h

theorem Stein.cost (r : ι → ℝ) :
    Integrable (fun z => rotationWeight g r z ^ 2) (P.prod (normalProduct u)) ∧
      (∫ z, rotationWeight g r z ^ 2 ∂P.prod (normalProduct u)) = rotationCost P u r g := by
  have hu (i) := (h.positive i).le
  have hi (i : ι) := ((h.gLp i).integrable_sq.const_mul (u i)).const_mul (r i ^ 2)
  have hm := ((rotation_meas h.drift r).pow_const (2:ℕ)).aestronglyMeasurable
    (μ := P.prod (normalProduct u))
  have hj := (integrable_prod_iff hm).mpr (by
    refine ⟨ae_of_all _ fun x => ?_,?_⟩
    · exact (lin_lp hu (fun i => r i * g i x) 2 (by norm_num)).integrable_sq
    simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ)),rotation_second hu]
    exact integrable_finset_sum _ fun i _ => hi i)
  refine ⟨hj,?_⟩
  rw [integral_prod _ hj]
  simp only [rotation_second hu,integral_finset_sum _ (fun i _ => hi i),
    integral_const_mul,rotationCost]

theorem Stein.weight (r : ι → ℝ) :
    Integrable (rotationWeight g r) (P.prod (normalProduct u)) ∧
    (∫ z, |rotationWeight g r z| ∂P.prod (normalProduct u)) ≤ √(rotationCost P u r g) := by
  obtain ⟨hi,he⟩ := h.cost r
  have hj := (memLp_two_iff_integrable_sq
    (rotation_meas h.drift _).aestronglyMeasurable).mpr hi
  have ht := hj.integrable (by norm_num)
  refine ⟨ht,le_sqrt_of_sq_le ?_⟩
  rw [← he]
  exact mean_sq_bound ht.abs (by simpa only [sq_abs] using hi) |>.trans_eq
    (by simp only [sq_abs])

end Kawasaki.Reversal
