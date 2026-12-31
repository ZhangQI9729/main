import Kawasaki.RealAction
import Kawasaki.UniqueSolution

/-! Field values as real distributions, continuous in time, preserving the prescribed mass. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}

def FieldVersions.asDual (Y : FieldVersions H W) (t : ℝ) :=
  classical ∘ fromLittle H 1 ∘ Y.state zero_lt_one t

omit m in
theorem TorusDist.test_value (w : TorusDist) (S : Finset Frequency) (z : Spectrum) :
    ((classical w).eval (partialTest S z)).re = polyPair S z w.modes := by
  change (w.action (partialTest S z)).re = _
  rw [w.distribution.partial_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : w.action (basis j) = w.modes (-j) := by simpa only [neg_neg] using w.mode (-j)
  rw [he,mul_comm]

theorem FieldVersions.dual_cont (Y : FieldVersions H W) (w : W) :
    Continuous (fun t => Y.asDual t w) :=
  classical.continuous.comp ((little_cont H zero_le_one).comp (Y.state_cont zero_lt_one w))

omit [IsProbabilityMeasure P] in
theorem MartingaleSolution.dual_adapted (h : MartingaleSolution P 𝓕 Y M a d ν A χ G L)
    {t : ℝ} (ht : 0 ≤ t) : Measurable[𝓕 t] (Y.asDual t) := by
  rw [FieldVersions.asDual,Y.state_eq _ ht]
  exact classical.continuous.measurable.comp ((little_cont H zero_le_one).measurable.comp
    (h.adapted t ht))

omit [IsProbabilityMeasure P] in
theorem MartingaleSolution.dual_mass (h : MartingaleSolution P 𝓕 Y M a d ν A χ G L) :
    ∀ᵐ w ∂P, ∀ t, 0 ≤ t → (Y.asDual t w).real ∧ (Y.asDual t w).eval (basis 0) = M := by
  filter_upwards [h.mass] with w hw t ht
  simp only [FieldVersions.asDual,Function.comp_apply,real_iff,eval_one,modes_little H zero_le_one,
    Y.state_eq _ ht]
  exact (hw t ht 1 zero_lt_one).symm

end Kawasaki

