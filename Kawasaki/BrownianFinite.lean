import Kawasaki.ConditionalProduct
import Kawasaki.BrownianTimes

/-! The conditional law of a finite rectangular array of observations
is a product over coordinates. The same laws work on every probability
space carrying the specified martingales. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Kawasaki.BrownianTimes
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {T : ℝ} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}

variable [Fintype ι]

theorem finiteLaw (v : ι → ℝ) (S : Finset (Window T)) :
    ∃ μ : ι → Measure (S → ℝ), (∀ i, IsProbabilityMeasure (μ i)) ∧
    ∀ {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ m} {B : ι → ℝ → W → ℝ}, DiagonalBracket P 𝓕 T B v →
        ConditionalLaw P (𝓕 0) (observations S B) (Measure.pi μ) := by
  induction S using Finset.induction_on_max with
  | h0 =>
    let μ : ι → Measure (↥(∅ : Finset (Window T)) → ℝ) := fun _ => Measure.dirac 0
    haveI : ∀ i, IsProbabilityMeasure (μ i) := fun _ => by unfold μ; infer_instance
    refine ⟨μ,this,?_⟩
    intro W m P hp 𝓕 B _
    have he : Measure.pi μ = Measure.dirac 0 := by
      ext A _
      rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
      · simp
      have hu : A = univ := eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
      rw [hu,measure_univ,measure_univ]
    rw [he,show observations (∅ : Finset (Window T)) B = fun _ => 0 from
      funext fun _ => Subsingleton.elim _ _]
    exact ConditionalLaw.const _ _ _ _
  | step t S ht ih =>
    obtain ⟨μ,hm,h⟩ := ih
    let ν (i : ι) := gaussianReal 0 ((t.val-last S)*v i).toNNReal
    haveI : ∀ i, IsProbabilityMeasure (ν i) := fun _ => by unfold ν; infer_instance
    refine ⟨fun i => ((μ i).prod (ν i)).map (append S t),
      fun _ => Measure.isProbabilityMeasure_map (measurable_append S t).aemeasurable,?_⟩
    intro W m P hp 𝓕 B hB
    obtain ⟨h0,h1⟩ := last_le ht
    have hy : ConditionalLaw P (𝓕 (last S)) (jointInc B (last S) t.val) (Measure.pi ν) :=
      hB.gaussian h0 h1 t.property.2
    have he := (h hB).combine hy h0 (measurable hB S) (measurable_append S t)
    rw [append_eq hB] at he
    exact he

theorem finiteMarginals (h : DiagonalBracket P 𝓕 T B v) (S : Finset (Window T)) :
    ConditionalLaw P (𝓕 0) (observations S B)
      (Measure.pi fun i => P.map fun w => observations S B w i) := by
  classical
  obtain ⟨μ,hm,hf⟩ := finiteLaw v S
  have hg := hf h
  have he (i : ι) : P.map (fun w => observations S B w i) = μ i := by
    change P.map (Function.eval i ∘ observations S B) = _
    rw [← Measure.map_map (measurable_pi_apply _) hg.meas,hg.law,Measure.pi_map_eval]
    simp
  simp_rw [he]
  exact hg

end Kawasaki.BrownianTimes
