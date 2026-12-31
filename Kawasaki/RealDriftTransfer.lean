import Kawasaki.RadiusPathDrift
import Kawasaki.StationaryTransfer

/-! l:wick-transfer (ii), with real cutoff radius and a continuous version adapted already to the natural filtration. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Kawasaki
open Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s D ν A χ : ℝ} {W : Type}

variable [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : FieldVersions H W} {F : WickMap H}

theorem radius_uniform (h : χ ≠ 0 → BothApproximations P Y D 3 F)
    (T ν A : ℝ) (p : Probe) (b : Bool) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun j => P.real (discrepancy T δ (p.drift ν A χ (Y.state zero_lt_one)
      (fun t w => F (Y.state zero_lt_one t w)))
        (integrated (Y.state zero_lt_one) (p.radius H (-1) D ν A χ b j)))) atTop (𝓝 0) := by
  by_cases hc : χ = 0
  · have he (j : ℝ) : discrepancy T δ (p.drift ν A χ (Y.state zero_lt_one)
        (fun t w => F (Y.state zero_lt_one t w)))
        (integrated (Y.state zero_lt_one) (p.radius H (-1) D ν A χ b j)) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro w ⟨t,_,ht⟩
      simp only [Probe.drift,integrated,Probe.radius,radiusDrift,driftFunctional,
        driftTest,hc,zero_mul,dist_self] at ht
      exact ht.not_ge hδ.le
    simp only [he,measureReal_empty]
    exact tendsto_const_nhds
  haveI : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩
  obtain ⟨hi,ht⟩ := h hc T 8 (by norm_num)
  let C := |χ| * pairingCost (-(1/8)) p.support (lapCoeff p.z)
  have hc' : 0 ≤ C := mul_nonneg (abs_nonneg _) (pairingCost_nonneg _ _ _)
  apply Chaos.tendsto_of_unitRadii
  intro r hr
  have hr' : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun i => (hr i).1) tendsto_natCast_atTop_atTop
  refine uniform_of_distance ((ht b).comp hr') (mul_nonneg hc'
    (show 0 ≤ timeCost T from ENNReal.toReal_nonneg)) ?_ δ hδ
  intro i
  filter_upwards [hi] with w hw t hu
  have hv := p.radius_control (Y.state zero_lt_one) (fun s u => F (Y.state zero_lt_one s u))
    w ν A χ D b (r i) (Y.state_cont zero_lt_one w).continuousOn hw hu
  refine hv.trans ?_
  rw [mul_assoc C (timeCost T),mul_comm (timeCost T)]
  exact mul_le_mul_of_nonneg_left (l8_l1
    (X := radiusCut H (1/8) D 3 b (r i) ∘ Y.base) (Y := F ∘ Y.base) (w := w)
    (time_cont_lp ((radiusPower_cont _ _ _ _ _).comp
      (Y.state_cont zero_lt_one w)).continuousOn T) hw) hc'

end Kawasaki

