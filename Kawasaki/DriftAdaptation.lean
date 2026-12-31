import Kawasaki.DualNoise
import Kawasaki.ContinuousOriginal

/-! The integrated cubic on a single window, without a time-independent version. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}

theorem WickOn.removeDrift {D : ℝ} (h : WickOn P Y D T 3 L) (ν A χ : ℝ) :
    RemoveDrift P (Y.state zero_lt_one) (fun t w => L (w,t)) D ν A χ T := by
  haveI : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩
  intro p
  let C := |χ| * pairingCost (-(1/8)) p.support (lapCoeff p.z)
  have hc : 0 ≤ C := mul_nonneg (abs_nonneg _) (pairingCost_nonneg _ _ _)
  refine uniform_of_distance h.2.2 (mul_nonneg hc
    (show 0 ≤ timeCost T from ENNReal.toReal_nonneg)) ?_
  intro j
  filter_upwards [h.2.1] with w hw t ht
  have hu := p.drift_control (Y.state zero_lt_one) (fun r u => L (u,r))
    w ν A χ D j (Y.state_cont zero_lt_one w).continuousOn hw ht
  refine hu.trans ?_
  rw [mul_assoc C (timeCost T),mul_comm (timeCost T)]
  exact mul_le_mul_of_nonneg_left (l8_l1
    (X := wickField H (-1) (-(1/8)) D 3 j ∘ Y.base) (Y := L) (w := w)
    (time_cont_lp ((wickField_cont _ _ _ _ _ _).comp
      (Y.state_cont zero_lt_one w)).continuousOn T) hw) hc


theorem RemoveDrift.adaptedVersion {D : ℝ} (hv : RemoveDrift P (Y.state zero_lt_one)
    (fun t w => L (w,t)) D ν A χ T) (hT : 0 ≤ T) (p : Probe) :
    ∃ M, AdaptedVersion P Y.history T (processMP Y L ν A χ p) M := by
  obtain ⟨B,hB⟩ := (hv p).version Y.history (fun _ => integrated_start _ _)
    (fun j _ ht => integrated_adapted (Y := Y.state zero_lt_one)
      (fun r => Y.measurable _ (max 0 r)) (fun w => (Y.state_cont _ w).continuousOn)
      (p.cut_cont _ _ _ _ _ _ j).measurable ht.1)
    (fun j => integrated_cont (Y := Y.state zero_lt_one)
      (fun w => (Y.state_cont _ w).continuousOn) (p.cut_cont _ _ _ _ _ _ j) hT)
  let M := fluctuation (Y.state zero_lt_one) (p.view H (-1)) B
  have he : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, M t w = processMP Y L ν A χ p t w := by
    filter_upwards [hB.equal] with w hw' t ht
    rw [processMP,Probe.mp,fluctuation]
    change _ - _ - B t w = _
    rw [hw' t ht]
  refine ⟨M,?_,?_,?_,he⟩
  · ext; simp [M,fluctuation,hB.zero]
  · intro t ht
    have ht' := (Y.adapted zero_lt_one t).measurable
    have h0 := (Y.adapted zero_lt_one 0).measurable.mono (Y.history.mono ht.1) le_rfl
    have hc := (p.view_cont H (-1)).measurable
    exact ((hc.comp ht').sub (hc.comp h0)).sub (hB.adapted t ht)
  · filter_upwards [hB.cont] with w hw'
    exact (((p.view_cont H (-1)).comp (Y.state_cont zero_lt_one w)).continuousOn.sub
      continuousOn_const).sub hw'

end Kawasaki

