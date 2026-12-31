import Kawasaki.EnergyReading

/-! The domain of inputs admitting the common energy estimates is Borel. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}

theorem eventually_meas {E : Type} [MeasurableSpace E] {f : ℕ → E → ℝ}
    (hf : ∀ n, Measurable (f n)) (K : ℝ) :
    MeasurableSet {x | ∀ᶠ n in atTop, f n x ≤ K} := by
  simp only [eventually_atTop,Set.setOf_exists,Set.setOf_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => measurableSet_le (hf n) measurable_const

theorem bounded_meas {E : Type} [MeasurableSpace E] {f : ℕ → E → ℝ}
    (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {x | ∃ K : ℝ, ∀ᶠ n in atTop, f n x ≤ K} := by
  have he (x) : (∃ K : ℝ, ∀ᶠ n in atTop, f n x ≤ K) ↔
      ∃ m : ℕ, ∀ᶠ n in atTop, f n x ≤ (m:ℝ) := by
    constructor
    · rintro ⟨K,hK⟩
      obtain ⟨m,hm⟩ := exists_nat_gt K
      exact ⟨m,hK.mono fun _ h => h.trans hm.le⟩
    exact fun ⟨m,h⟩ => ⟨_,h⟩
  simp_rw [he]
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion fun _ => eventually_meas hf _

def usable (ht : 0 ≤ T) (H : Cutoff ρ) (M D χ : ℝ) (φ : ℕ → ℕ) : Set (Paths H T) :=
  {p | p ∈ compatible ht H M D χ φ ∧ SquareControl χ D T φ (extend ht p) ∧
    Vanish χ D T φ (extend ht p) (selectedCube ht D χ φ p)}

theorem selectedCube_meas (ht : 0 ≤ T) (H : Cutoff ρ) (D χ : ℝ) (φ : ℕ → ℕ) :
    Measurable (fun q : Paths H T × ℝ => selectedCube ht D χ φ q.1 q.2) := by
  by_cases hc : χ = 0
  · simp only [selectedCube,hc,if_true,Pi.zero_apply]; exact measurable_const
  simp only [selectedCube,if_neg hc]; exact values_joint _ _ _ _

theorem usable_meas (ht : 0 ≤ T) (H : Cutoff ρ) (M D χ : ℝ) (φ : ℕ → ℕ) :
    MeasurableSet (usable ht H M D χ φ) := by
  apply (compatible_meas ht M D χ φ).inter
  have he := extend_joint (H := H) ht
  have hf := selectedCube_meas ht H D χ φ
  refine MeasurableSet.inter ?_ ?_
  · apply bounded_meas (f := fun n p => ∫ t, powerSize χ D (φ n) (extend ht p t)^8 ∂timeLaw T)
    intro n
    exact (((power_cont H (φ n) χ D).measurable.comp he).pow_const 8).stronglyMeasurable.integral_prod_right'.measurable
  apply measurableSet_tendsto_fun (l := atTop) (g := fun _ => 0) (f := fun n p =>
    ∫ t, residualSq χ D (φ n) (extend ht p t) (selectedCube ht D χ φ p t) ∂timeLaw T) _ measurable_const
  intro n
  have hm : Measurable (fun q : Paths H T × ℝ => residualSq χ D (φ n) (extend ht q.1 q.2)
      (selectedCube ht D χ φ q.1 q.2)) := by
    by_cases hc : χ = 0
    · simp only [residualSq,hc,if_true]; exact measurable_const
    simp only [residualSq,if_neg hc,remainder]
    exact (((approx_cont H (φ n)).measurable.comp hf).sub
      ((wickAt_cont H D 3 (φ n)).measurable.comp he)).norm.pow_const 2
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem usable_ready (ht : 0 ≤ T) {p : Paths H T} (hp : p ∈ usable ht H M D χ φ) :
    Ready M D χ T φ (extend ht p) (selectedCube ht D χ φ p) := by
  by_cases hc : χ = 0
  · subst χ; rw [selectedCube,if_pos rfl]; exact Ready.linear (extend_cont _ _) hp.1.1
  have hh := hp.1.2 hc
  rw [selectedCube,if_neg hc]
  have hv := hp.2.2
  rw [selectedCube,if_neg hc] at hv
  refine ⟨extend_cont _ _,hh.1,hh.2.cube,?_,hp.2.1,hv⟩
  filter_upwards [hh.2.point,ae_restrict_mem measurableSet_Ioc] with t hu hr
  exact hu.real (hh.1 t (Ioc_subset_Icc_self hr)).2

end Kawasaki.Energy

