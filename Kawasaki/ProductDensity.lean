import Kawasaki.QuadraticTilt
import Mathlib.Probability.Independence.Integration

/-! Projection of a finite product of normalized coordinate densities.
The base and tilted products may both be infinite. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Quadratic
variable {ι Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r v w p q C c : ℝ} {a d ν A M : ℝ}

theorem map_density {E D : Type} [MeasurableSpace E] [MeasurableSpace D] (μ : Measure E)
    {f : E → D} (hf : Measurable f) {g : D → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs,
    setLIntegral_map hs hg hf]
  rfl

theorem finite_density [Fintype ι] {μ η : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (η i)]
    {g : ι → ℝ → ℝ≥0∞} (hg : ∀ i, Measurable (g i))
    (he : ∀ i, (μ i).withDensity (g i) = η i) :
    (Measure.pi μ).withDensity (fun x => ∏ i, g i (x i)) = Measure.pi η := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  have hm : MeasurableSet (Set.univ.pi s) := MeasurableSet.pi Set.countable_univ fun i _ => hs i
  let F (i : ι) := (s i).indicator (g i)
  have hf (i : ι) : Measurable (F i) := (hg i).indicator (hs i)
  have hi : iIndepFun (fun i (x : ι → ℝ) => F i (x i)) (Measure.pi μ) :=
    iIndepFun_pi (X := F) (fun i => (hf i).aemeasurable)
  have hu : (Set.univ.pi s).indicator (fun x => ∏ i, g i (x i)) =
      fun x => ∏ i, F i (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem
        (hx i (Set.mem_univ i)) (g i)).symm
    rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_univ_pi] at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (show F i (x i) = 0 from Set.indicator_of_notMem hi _)).symm
  rw [withDensity_apply _ hm,← lintegral_indicator hm,hu,
    lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi (fun i => (hf i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← he i,withDensity_apply _ (hs i),← lintegral_indicator (hs i)]
  exact (measurePreserving_eval μ i).lintegral_comp (hf i)

variable {μ η : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (η i)]
    {g : ι → ℝ → ℝ≥0∞}

theorem projection_density (hg : ∀ i, Measurable (g i)) (he : ∀ i, (μ i).withDensity (g i) = η i)
    (S : Finset ι) :
    ((Measure.infinitePi μ).withDensity (fun x => ∏ i ∈ S, g i (x i))).map S.restrict =
      (Measure.infinitePi η).map S.restrict := by
  let F (x : S → ℝ) := ∏ i : S, g i (x i)
  have hf : Measurable F := Finset.measurable_prod _ fun i _ => (hg _).comp (measurable_pi_apply i)
  have h : (fun x : ι → ℝ => ∏ i ∈ S, g i (x i)) = F ∘ S.restrict := by
    funext x
    exact (Finset.prod_attach S fun i => g i (x i)).symm
  rw [h,map_density _ S.measurable_restrict hf,Measure.infinitePi_map_restrict,
    Measure.infinitePi_map_restrict]
  exact finite_density (g := fun i : S => g i) (fun i => hg i) (fun i => he i)

theorem subprojection {P Q : Measure (ι → ℝ)} {S T : Finset ι}
    (h : P.map S.restrict = Q.map S.restrict) (ht : T ⊆ S) :
    P.map T.restrict = Q.map T.restrict := by
  let F (x : S → ℝ) (i : T) := x ⟨i,ht i.property⟩
  have hf : Measurable F := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have he := congrArg (Measure.map F) h
  rw [Measure.map_map hf S.measurable_restrict,Measure.map_map hf S.measurable_restrict] at he
  exact he

end Kawasaki.Quadratic
