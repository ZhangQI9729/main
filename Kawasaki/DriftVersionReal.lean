import Kawasaki.RealDriftTransfer

/-! Adapted continuous primitive with the uniform real-radius approximation on either cutoff family. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Kawasaki
open Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s D ν A χ : ℝ} {W : Type}

variable [MeasurableSpace W] {P Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Y : FieldVersions H W} {U V : WickMap H} {M a d : ℝ}

theorem StationarySolution.drift_transfer (h : StationarySolution Q Y M a d ν A χ U V)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 ≤ χ)
    (hac : P ≪ Q) (hT : 0 ≤ T) (p : Probe) :
    let L := p.drift ν A χ (Y.state zero_lt_one) (fun t w => V (Y.state zero_lt_one t w))
    (∃ B, AdaptedVersion P Y.history T L B) ∧
    ∀ (b : Bool) (δ : ℝ), 0 < δ →
      Tendsto (fun j => P.real (discrepancy T δ L (integrated (Y.state zero_lt_one)
        (p.radius H (-1) (wickScale a d ν) ν A χ b j)))) atTop (𝓝 0) := by
  intro L
  have hu := radius_uniform (χ := χ) (F := V) (fun he =>
    (stationary_transfer h ha hd hν (hc.lt_of_ne he.symm) hac).2.2) T ν A p
  refine ⟨?_,hu⟩
  have hv : UniformProb P T (fun i => integrated (Y.state zero_lt_one)
      (p.radius H (-1) (wickScale a d ν) ν A χ false i)) L :=
    fun δ hδ => (hu false δ hδ).comp tendsto_natCast_atTop_atTop
  exact hv.version Y.history (fun _ => integrated_start _ _)
    (fun i _ ht => integrated_adapted (Y := Y.state zero_lt_one)
      (fun r => Y.measurable _ (max 0 r)) (fun w => (Y.state_cont _ w).continuousOn)
      (p.radius_cont _ _ _ _ _ _ _ i).measurable ht.1)
    (fun i => integrated_cont (Y := Y.state zero_lt_one)
      (fun w => (Y.state_cont _ w).continuousOn) (p.radius_cont _ _ _ _ _ _ _ i) hT)

end Kawasaki

