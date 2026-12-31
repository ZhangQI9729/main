import Kawasaki.ConditionalLaw
import Mathlib.Probability.Process.Filtration

/-! A product law on an earlier sigma algebra persists when one
appends a conditionally independent innovation. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Kawasaki.ConditionalLaw
variable {W E F D ι : Type} [m : MeasurableSpace W] [MeasurableSpace E]
    [MeasurableSpace F] [MeasurableSpace D] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {a b : ℝ}

theorem const (P : Measure W) (𝓕 : Filtration ℝ m) (a : ℝ) (x : E) :
    ConditionalLaw P (𝓕 a) (fun _ => x) (Measure.dirac x) where
  meas := measurable_const
  restrict A _ := by rw [Measure.map_const,Measure.restrict_apply_univ]

theorem pair {X : W → E} {Y : W → F} {μ : Measure E} {ν : Measure F}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hx : ConditionalLaw P (𝓕 a) X μ) (hy : ConditionalLaw P (𝓕 b) Y ν)
    (hab : a ≤ b) (hm : Measurable[𝓕 b] X) :
    ConditionalLaw P (𝓕 a) (fun w => (X w,Y w)) (μ.prod ν) where
  meas := hx.meas.prodMk hy.meas
  restrict A hA := by
    haveI : IsFiniteMeasure (P A • μ) := ⟨by simp [Measure.smul_apply,measure_lt_top]⟩
    rw [← Measure.prod_smul_left]
    symm
    apply Measure.prod_eq
    intro U V hU hV
    rw [Measure.map_apply (hx.meas.prodMk hy.meas) (hU.prod hV),
      Measure.restrict_apply ((hx.meas.prodMk hy.meas) (hU.prod hV)),
      show (fun w => (X w,Y w)) ⁻¹' (U ×ˢ V) ∩ A = (A ∩ X ⁻¹' U) ∩ Y ⁻¹' V by
        ext; simp [and_comm,and_assoc],
      hy.event ((𝓕.mono hab _ hA).inter (hm hU)) hV,hx.event hA hU,
      Measure.smul_apply,smul_eq_mul]

variable [Fintype ι]

theorem combine {X : W → ι → E} {Y : W → ι → F} {μ : ι → Measure E} {ν : ι → Measure F}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hx : ConditionalLaw P (𝓕 a) X (Measure.pi μ)) (hy : ConditionalLaw P (𝓕 b) Y (Measure.pi ν))
    (hab : a ≤ b) (hm : Measurable[𝓕 b] X) {g : E × F → D} (hg : Measurable g) :
    ConditionalLaw P (𝓕 a) (fun w i => g (X w i,Y w i))
      (Measure.pi fun i => ((μ i).prod (ν i)).map g) := by
  have he := (measurePreserving_arrowProdEquivProdArrow E F ι μ ν).symm _
  have hxy := (hx.pair hy hab hm).map he.measurable
  rw [he.map_eq] at hxy
  have hp := hxy.map (show Measurable (fun x : ι → E × F => fun i => g (x i)) by fun_prop)
  rw [Measure.pi_map_pi (f := fun _ => g) (fun _ => hg.aemeasurable)] at hp
  exact hp

end Kawasaki.ConditionalLaw
