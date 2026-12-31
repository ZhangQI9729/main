import Kawasaki.FactorClosure
import Kawasaki.LevyVector

/-! Conditional characteristic functions of finite linear combinations
determine independence of the entire generated sigma algebra. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Kawasaki
variable {W ι : Type} {𝓖 : MeasurableSpace W} [m : MeasurableSpace W] {P : Measure W}
    [IsProbabilityMeasure P]

theorem WaveFactor.finite [Fintype ι] {X : W → ι → ℝ} (hm : Measurable X)
    (h : ∀ A, MeasurableSet[𝓖] A → ∀ u : ι → ℝ,
      WaveFactor P A (fun w => ∑ i, u i * X w i)) :
    ConditionalLaw P 𝓖 X (P.map X) where
  meas := hm
  restrict A ha := by
    classical
    haveI : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hm.aemeasurable
    haveI : IsFiniteMeasure (P A • P.map X) := ⟨by simp [Measure.smul_apply,measure_lt_top]⟩
    apply Measure.ext_of_charFunDual
    funext L
    have he := h A ha (dualCoeff L)
    unfold WaveFactor at he
    simp_rw [dualCoeff_apply] at he
    rw [charFunDual_apply,charFunDual_apply,integral_smul_measure,
      integral_map hm.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun y => Complex.exp ((L y:ℂ)*Complex.I)) _),
      integral_map hm.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun y => Complex.exp ((L y:ℂ)*Complex.I)) _)]
    exact he

theorem WaveFactor.independent {X : ι → W → ℝ} (hm : ∀ i, Measurable (X i)) (h𝓖 : 𝓖 ≤ m)
    (h : ∀ A, MeasurableSet[𝓖] A → ∀ (S : Finset ι) (u : S → ℝ),
      WaveFactor P A (fun w => ∑ i : S, u i * X i.val w)) :
    Indep 𝓖 (⨆ i, MeasurableSpace.comap (X i) inferInstance) P := by
  classical
  let G (S : Finset ι) := ⨆ i : S, MeasurableSpace.comap (X i.val) inferInstance
  have hg (S : Finset ι) : Indep (G S) 𝓖 P := by
    have hs : Measurable (fun w (i : S) => X i.val w) :=
      measurable_pi_lambda _ fun i => hm i.val
    have hi := (WaveFactor.finite hs (fun A ha => h A ha S)).indep.symm
    apply indep_of_indep_of_le_left hi
    exact iSup_le fun i => MeasurableSpace.comap_le_comap_pi (g := fun i : S => X i.val) i
  have hle (S : Finset ι) : G S ≤ m := iSup_le fun i => (hm i.val).comap_le
  have hmo : Monotone G := fun _ T hst => iSup_le fun i =>
    le_iSup_of_le (⟨i.val,hst i.property⟩ : ↥T) le_rfl
  apply indep_of_indep_of_le_right (indep_iSup_of_monotone hg hle h𝓖 hmo).symm
  exact iSup_le fun i => le_iSup_of_le ({i} : Finset ι)
    (le_iSup_of_le (⟨i,Finset.mem_singleton_self i⟩ : ↥({i} : Finset ι)) le_rfl)

end Kawasaki
