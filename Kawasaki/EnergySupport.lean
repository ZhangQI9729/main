import Kawasaki.EnergySpectrum
import Kawasaki.FreeSupport
import Kawasaki.GaussianShift
import Kawasaki.GaussianAC
import Kawasaki.CanonicalLaw
import Mathlib.MeasureTheory.Measure.Support

/-! The reference field, and therefore both canonical laws, have full
support in the affine energy space. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {u v : Spectrum} {x y : Phase} {i : RealMode} {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
open Reversal
variable {D : ℝ} {μ : Measure Phase} {Φ : ProbabilityMeasure Spectrum}

theorem state_ae (H : Cutoff ρ) (M : ℝ) (hD : 0 < D) :
    ∀ᵐ u ∂Wick.reference M D, amplitudes (state u) = read u := by
  obtain ⟨Y,hY⟩ := Wick.realize_reference H M hD (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [hY.agrees] with u hu
  rw [← hu]
  exact place_mode (by norm_num) _

theorem state_product (H : Cutoff ρ) (M : ℝ) (hD : 0 < D) :
    ((Wick.reference M D).map state).map amplitudes = Quadratic.product (weight D) := by
  rw [Measure.map_map amplitudes_cont.measurable state_meas,
    ← Wick.reference_read M D]
  exact Measure.map_congr (state_ae H M hD)

theorem axis_shift (x : Phase) (i : RealMode) (s : ℝ) :
    amplitudes (x + axis i s) = shift i (√(rate i)*s) (amplitudes x) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [amplitudes,axis_same,mul_add]
  · simp [shift_other h,amplitudes,axis_other h]

theorem axis_ac (H : Cutoff ρ) (M : ℝ) (hD : 0 < D) (i : RealMode) (s : ℝ) :
    ((Wick.reference M D).map state).map (· + axis i s) ≪ (Wick.reference M D).map state := by
  apply lift_ac amplitudes_embed
  rw [Measure.map_map amplitudes_cont.measurable (show Measurable (· + axis i s : Phase → Phase) by fun_prop),
    show amplitudes ∘ (· + axis i s) = shift i (√(rate i)*s) ∘ amplitudes from
      funext fun x => axis_shift x i s,
    ← Measure.map_map (shift_meas _ _) amplitudes_cont.measurable,state_product H M hD]
  exact shift_ac (RealMode.weight_pos hD i) _

theorem open_pos_of_axes [IsProbabilityMeasure μ] (hm : ∀ i s, μ.map (· + axis i s) ≪ μ) :
    μ.IsOpenPosMeasure := by
  have hs (i : RealMode) (s : ℝ) :
      μ.support ⊆ (· + axis i s) ⁻¹' μ.support := by
    have hc : Continuous (· + axis i s : Phase → Phase) := continuous_id.add continuous_const
    apply Measure.support_subset_of_isClosed (Measure.isClosed_support.preimage hc)
    exact ae_of_ae_map hc.measurable.aemeasurable ((hm i s).ae_le Measure.support_mem_ae)
  obtain ⟨x,hx⟩ := Measure.nonempty_support (μ := μ) (IsProbabilityMeasure.ne_zero μ)
  have full (y : Phase) : y ∈ μ.support := by
    have ht := Filter.Tendsto.const_add x (phase_sum (y-x))
    rw [add_sub_cancel] at ht
    apply Measure.isClosed_support.mem_of_tendsto ht
    apply Eventually.of_forall
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hx
    | insert i S hi ih =>
      rw [Finset.sum_insert hi,add_comm (axis i _),← add_assoc]
      exact hs i _ ih
  constructor
  rintro U hu ⟨y,hy⟩
  exact ((Measure.mem_support_iff_forall y).mp (full y) U (hu.mem_nhds hy)).ne'

theorem canonical_support (hg : Wick.Canonical M a d ν A χ Φ)
    (H : Cutoff ρ) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) :
    (Φ.toMeasure.map state).IsOpenPosMeasure := by
  have hD := Wick.scale_pos ha hd hν
  haveI := Measure.isProbabilityMeasure_map (μ := Wick.reference M (wickScale a d ν)) state_meas.aemeasurable
  haveI := open_pos_of_axes (axis_ac H M hD)
  obtain ⟨_,_,_,_,hz⟩ := hg
  constructor
  intro U hu hun
  exact ((hz.ac_rev.map state_meas).pos_mono (hu.measure_pos _ hun)).ne'

end Kawasaki.Energy

