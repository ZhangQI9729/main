import Kawasaki.AllLp

/-! Weak limits of finite weighted arrays. Test by bounded continuous
functions, then truncate to transfer nonnegative unbounded moments. -/
open MeasureTheory Filter Finset
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Kawasaki
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {I : ℕ → Type*} [∀ n, Fintype (I n)] {w : ∀ n, I n → ℝ}
    {U : ∀ n, I n → E} {μ : Measure E} [IsFiniteMeasure μ]

def WeakArray (w : ∀ n, I n → ℝ) (U : ∀ n, I n → E) (μ : Measure E) :=
  ∀ F : E →ᵇ ℝ, Tendsto (fun n => ∑ x, w n x * F (U n x)) atTop (𝓝 (∫ x, F x ∂μ))

namespace WeakArray
theorem moment (h : WeakArray w U μ) (hw : ∀ n x, 0 ≤ w n x)
    {F : E → ℝ} (hf : Continuous F) (hp : ∀ x, 0 ≤ F x) {C : ℝ}
    (hu : ∀ᶠ n in atTop, ∑ x, w n x*F (U n x) ≤ C) :
    Integrable F μ ∧ (∫ x, F x ∂μ) ≤ C := by
  let G (j : ℕ) (x : E) := min (j:ℝ) (F x)
  have hc (j) : Continuous (G j) := continuous_const.min hf
  have hg (j x) : 0 ≤ G j x := le_min (Nat.cast_nonneg _) (hp x)
  have hb (j x) : ‖G j x‖ ≤ (j:ℝ) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hg j x)]; exact min_le_left _ _
  apply limit_moment (f := G) (fun j => (hc j).measurable) hg
    (fun j => Integrable.of_bound (hc j).aestronglyMeasurable _ (Eventually.of_forall (hb j)))
  · intro j
    let A := BoundedContinuousFunction.mkOfBound ⟨G j,hc j⟩ (2*j)
      (fun x y => (dist_le_norm_add_norm _ _).trans (by change ‖G j x‖ + ‖G j y‖ ≤ 2*j; linarith [hb j x,hb j y]))
    refine le_of_tendsto (h A) ?_
    filter_upwards [hu] with n hn
    exact (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hw n x)).trans hn
  · intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F x))] with j hj
    exact (min_eq_right hj).symm

theorem allLp {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {U : ∀ n, I n → E} {μ : Measure E} [IsFiniteMeasure μ]
    (h : WeakArray w U μ) (hw : ∀ n x, 0 ≤ w n x)
    (hm : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∑ x, w n x * ‖U n x‖^j ≤ C) :
    AllLp μ (fun x => x) := by
  apply AllLp.of_pow continuous_id.aestronglyMeasurable
  intro j
  obtain ⟨C,hC⟩ := hm j
  exact (h.moment hw (continuous_norm.pow j) (fun _ => by positivity) hC).1

end WeakArray
end Kawasaki
