import Kawasaki.Grid
import Kawasaki.PathRecovery

/-! Connect the finite Gibbs sums with the probability measures in the entropy estimates.
The sector is enforced by zero weights on its complement. -/
open MeasureTheory InformationTheory Finset
open scoped ENNReal Topology
noncomputable section
namespace Kawasaki.Kac
variable {I : Type*} [Fintype I] [DecidableEq I] (k : Kac I) (β : ℝ) (m : ℤ)
  (hm : |m| ≤ (Fintype.card I : ℤ)) (hp : m ≡ (Fintype.card I : ℤ) [ZMOD 2])

def canonical : ProbabilityMeasure (Config I) := by
  let p := Measure.sum (fun σ : Config I => ENNReal.ofReal (k.gibbs β m σ) • Measure.dirac σ)
  have h : p Set.univ = 1 := by
    unfold p
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => k.gibbs_nonneg β m i),
      k.gibbs_sum β m hm hp, ENNReal.ofReal_one]
  exact ⟨p, isProbabilityMeasure_iff.mpr h⟩

theorem canonical_singleton (σ : Config I) :
    (k.canonical β m hm hp : Measure (Config I)) {σ} = ENNReal.ofReal (k.gibbs β m σ) := by
  unfold canonical
  rw [ProbabilityMeasure.coe_mk, Measure.sum_apply _ (measurableSet_singleton _), tsum_fintype]
  simp [Measure.smul_apply, Set.indicator, mul_ite]

theorem canonical_support :
    ∀ᵐ σ ∂(k.canonical β m hm hp : Measure (Config I)), mag σ = m := by
  unfold canonical
  rw [ProbabilityMeasure.coe_mk, Measure.ae_sum_iff]
  intro σ
  by_cases h : mag σ = m
  · exact Measure.ae_smul_measure (by simp [h]) _
  · simp [gibbs, weight, h]

theorem ac_iff_sector (P : Measure (Config I)) :
    P ≪ (k.canonical β m hm hp : Measure (Config I)) ↔ ∀ᵐ σ ∂P, mag σ = m := by
  refine ⟨fun h => h.ae_le (k.canonical_support β m hm hp), fun hs => ?_⟩
  intro s he
  apply measure_mono_null _ (ae_iff.mp hs)
  intro σ hσ
  change mag σ ≠ m
  intro h
  have zero := measure_mono_null (Set.singleton_subset_iff.mpr hσ) he
  rw [canonical_singleton, gibbs, weight, if_pos h, ENNReal.ofReal_eq_zero] at zero
  exact (div_pos (Real.exp_pos _) (k.part_pos β m hm hp)).not_ge zero

theorem canonical_integral (F : Config I → ℝ) :
    (∫ σ, F σ ∂(k.canonical β m hm hp : Measure (Config I))) = ∑ σ, k.gibbs β m σ * F σ := by
  have hi : Integrable F (k.canonical β m hm hp : Measure (Config I)) := Integrable.of_finite
  unfold canonical at hi ⊢
  rw [ProbabilityMeasure.coe_mk] at hi ⊢
  rw [integral_sum_measure hi, tsum_fintype]
  apply sum_congr rfl
  intro σ _
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (k.gibbs_nonneg _ _ _)]

theorem canonical_invariant {B : Type*} [Fintype B] (e : B → I × I)
    (α : ℝ) (F : Config I → ℝ) :
    (∫ σ, k.generator β e α F σ ∂(k.canonical β m hm hp : Measure (Config I))) = 0 := by
  rw [canonical_integral, invariant]

theorem canonical_reversible {B : Type*} [Fintype B] (e : B → I × I)
    (α : ℝ) (F G : Config I → ℝ) :
    (∫ σ, F σ * k.generator β e α G σ ∂(k.canonical β m hm hp : Measure (Config I))) =
    ∫ σ, G σ * k.generator β e α F σ ∂(k.canonical β m hm hp : Measure (Config I)) := by
  rw [canonical_integral, canonical_integral]
  simpa only [mul_assoc] using k.reversible β m e α F G

end Kawasaki.Kac

open Filter
namespace Kawasaki
/-- Application of the recovery sequence to the actual Gibbs measures. The
observation is extension of the rescaled Kac field; the equilibrium convergence
hypothesis here is the conclusion needed from th:identify. -/
theorem canonical_recovery {F : Type*} [MetricSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    (N : ℕ → ℕ) (k : ∀ n, Kac (Grid (N n))) (β δ : ℕ → ℝ) (m : ℕ → ℤ)
    (hm : ∀ n, |m n| ≤ (Fintype.card (Grid (N n)) : ℤ))
    (hp : ∀ n, m n ≡ (Fintype.card (Grid (N n)) : ℤ) [ZMOD 2])
    (Ext : ∀ n, (Grid (N n) → ℝ) → F) (p q : ProbabilityMeasure F) :
    let μ := fun n => (k n).canonical (β n) (m n) (hm n) (hp n)
    let X := fun n (σ : Config (Grid (N n))) => Ext n (fun x => (k n).field σ x / δ n)
    Tendsto (fun n => (μ n).map (measurable_of_countable (X n)).aemeasurable)
      atTop (𝓝 q) → klDiv (p : Measure F) q ≠ ∞ →
    ∃ init : ∀ n, ProbabilityMeasure (Config (Grid (N n))),
      (∀ n, ∀ᵐ σ ∂(init n : Measure (Config (Grid (N n)))), mag σ = m n) ∧
      Tendsto (fun n => (init n).map (measurable_of_countable (X n)).aemeasurable)
        atTop (𝓝 p) ∧
      (∀ n, klDiv (init n : Measure (Config (Grid (N n)))) (μ n) ≠ ∞) ∧
      (∃ C : ℝ, ∀ n, (klDiv (init n : Measure (Config (Grid (N n)))) (μ n)).toReal ≤ C) ∧
      Tendsto (fun n => klDiv (init n : Measure (Config (Grid (N n)))) (μ n)) atTop
        (𝓝 (klDiv (p : Measure F) q)) := by
  intro μ X hq h
  obtain ⟨init,hi,hf,hb,hc⟩ := realization μ X (fun n => measurable_of_countable _) hq p h
  refine ⟨init, fun n => ?_, hi, hf, hb, hc⟩
  exact ((k n).ac_iff_sector (β n) (m n) (hm n) (hp n) _).mp (klDiv_ne_top_iff.mp (hf n)).1
end Kawasaki
