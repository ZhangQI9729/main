import Kawasaki.EnergyWeighted

/-! The conditional channel law and its translation by a finite slope. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}

open Quadratic

theorem push_meas (p : Phase) (t : ℝ) :
    Measurable (fun x : Channels => x + push p t) := measurable_id.add measurable_const

theorem step_weighted (hσ : 0 < σ) (ht : 0 ≤ t) (hp : Sparse p) :
    Weighted (product (stepVariance σ t)) id (fun x => x + push p t) (weightStep σ p t) := by
  rcases ht.eq_or_lt with he|he
  · subst t
    have hh : product (stepVariance σ 0) = Measure.dirac 0 := by
      simpa only [product,law,stepVariance,zero_mul,Real.toNNReal_zero,gaussianReal_zero_var]
        using (Measure.infinitePi_dirac (0 : Channels))
    rw [hh]
    intro f hf
    simp [push_zero,weight_none]
  intro f hf
  have hm := hf.comp (push_meas p t)
  have ho := lintegral_withDensity_eq_lintegral_mul (product (stepVariance σ t))
    (weight_meas hp σ t) hm
  rw [gaussian_tilt hσ he hp,lintegral_map hm (show Measurable (fun x : Channels => x - push p t) from
    measurable_id.sub measurable_const)] at ho
  simpa only [Function.comp_apply,sub_add_cancel,Pi.mul_apply,id_eq] using ho.symm

theorem channel_law [IsProbabilityMeasure P]
    (h : DiagonalBracket P 𝓕 T B (fun i => σ * rate i)) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) :
    ConditionalLaw P (𝓕 s) (jointInc B s t) (product (stepVariance σ (t-s))) := by
  have hm : Measurable (jointInc B s t) :=
    measurable_pi_lambda _ fun i =>
      ((h.diag i).left.mart.inc_meas hs hst ht).mono (𝓕.le _) le_rfl
  refine ⟨hm,fun A hA => ?_⟩
  apply pi_law_ext
  intro S
  rw [Measure.map_map S.measurable_restrict hm,Measure.map_smul,
    product,Measure.infinitePi_map_restrict]
  exact (h.finite (f := (Subtype.val : S → RealMode)) hs hst ht Subtype.val_injective).restrict A hA

end Kawasaki.Energy

