import Kawasaki.Compensates

/-! Atomic jump measures and integrated intensities, both as random
measures on the predictable σ-field. A fixed nonnegative function G
assigns a weight to each possible state transition. -/
open MeasureTheory Filter Finset
open scoped ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
open PredSpace
variable {S B Ω : Type} [Fintype S] [Fintype B]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S}
    {a u b : ℝ} {G : S → S → ℝ}

theorem diagonal_nonneg (J : JumpSystem S B) (hp : ∀ x y, 0 ≤ G x y)
    (hg : ∀ x, G x x = 0) (x : S) : 0 ≤ J.diagonal G x := by
  rw [diagonal_eq J G hg]
  exact sum_nonneg fun _ _ => mul_nonneg (J.nonneg _ _) (hp _ _)

namespace Chain
variable (h : Chain ℓ μ X)

def atoms (a u b : ℝ) (G : S → S → ℝ) (w : Ω) : Measure (PredSpace h.past a) :=
  ∑ t ∈ (h.regular w).jumps u b, ENNReal.ofReal (G (h.leftState t w) (X t w)) •
    Measure.dirac (atTime h.past a t w)

def costs (a u b : ℝ) (G : S → S → ℝ) (w : Ω) : Measure (PredSpace h.past a) :=
  ((volume.restrict (Set.Ioc u b)).withDensity
    (fun t => ENNReal.ofReal (J.diagonal G (X t w)))).map (fun t => atTime h.past a t w)

instance atoms_finite (a u b : ℝ) (G : S → S → ℝ) (w : Ω) :
    IsFiniteMeasure (h.atoms a u b G w) := by
  constructor
  rw [atoms,Measure.finset_sum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

instance costs_finite (a u b : ℝ) (G : S → S → ℝ) (w : Ω) :
    IsFiniteMeasure (h.costs a u b G w) := by
  have hi : Integrable (fun t => J.diagonal G (X t w)) (volume.restrict (Set.Ioc u b)) :=
    (h.time_integrable _ u b w).1
  haveI := isFiniteMeasure_withDensity (lt_of_le_of_lt
    (lintegral_ofReal_le_lintegral_enorm (fun t => J.diagonal G (X t w))) hi.hasFiniteIntegral).ne
  unfold costs
  infer_instance

theorem atoms_integral (hp : ∀ x y, 0 ≤ G x y) (w : Ω)
    {f : PredSpace h.past a → ℝ} (hf : Measurable f) :
    (∫ p, f p ∂h.atoms a u b G w) =
      (h.regular w).jumpSum u b (fun t =>
        G (h.leftState t w) (X t w) * f (atTime h.past a t w)) := by
  rw [atoms,integral_finset_sum_measure]
  · apply sum_congr rfl; intro t _
    rw [integral_smul_measure,integral_dirac' f _ hf.stronglyMeasurable,
      ENNReal.toReal_ofReal (hp _ _),smul_eq_mul]
  · intro t _
    exact (integrable_dirac' hf.stronglyMeasurable (by finiteness)).smul_measure (by finiteness)

theorem costs_integral (hp : ∀ x y, 0 ≤ G x y) (hg : ∀ x, G x x = 0) (w : Ω)
    {f : PredSpace h.past a → ℝ} (hf : Measurable f) :
    (∫ p, f p ∂h.costs a u b G w) =
      ∫ t in Set.Ioc u b, J.diagonal G (X t w) * f (atTime h.past a t w) := by
  rw [costs,integral_map (measurable_time _ _ _).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (h.time_measurable w _).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (J.diagonal_nonneg hp hg _)]

theorem costs_integrable (hp : ∀ x y, 0 ≤ G x y) (hg : ∀ x, G x x = 0) (w : Ω)
    {f : PredSpace h.past a → ℝ} (hf : Measurable f) :
    Integrable f (h.costs a u b G w) ↔
    IntegrableOn (fun t => J.diagonal G (X t w) * f (atTime h.past a t w)) (Set.Ioc u b) := by
  rw [costs,integrable_map_measure hf.aestronglyMeasurable (measurable_time _ _ _).aemeasurable,
    integrable_withDensity_iff_integrable_smul' (h.time_measurable w _).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_def,smul_eq_mul,ENNReal.toReal_ofReal (J.diagonal_nonneg hp hg _),IntegrableOn]

end Chain
end Kawasaki.JumpSystem

