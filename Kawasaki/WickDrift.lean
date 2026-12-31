import Kawasaki.TimeEmbedding

/-! Hypothesis (iv) in p:subseq-mp follows from e:solutionwick.
The stable equation does not require a distinguished cube. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s D ν A χ : ℝ} {W : Type}

theorem Probe.drift_control (p : Probe) (Y : ℝ → W → Little H s)
    (Z : ℝ → W → Little H (-(1/8))) (w : W) (ν A χ D : ℝ) (j : ℕ)
    (hc : ContinuousOn (fun t => Y t w) (Ici 0))
    (hz : MemLp (fun t => Z t w) 8 (volume.restrict (Ioc 0 T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (p.drift ν A χ Y Z t w) (integrated Y (p.cut H s D ν A χ j) t w) ≤
      |χ| * pairingCost (-(1/8)) p.support (lapCoeff p.z) *
        ∫ r in Ioc 0 T, ‖wickField H s (-(1/8)) D 3 j (Y r w) - Z r w‖ := by
  let X := fun r => wickField H s (-(1/8)) D 3 j (Y r w)
  let B := fun r => p.cut H s D ν A χ j (Y r w)
  let R := fun r => driftFunctional H s (-(1/8)) ν A χ p.support p.z (Y r w) (Z r w)
  let C := |χ| * pairingCost (-(1/8)) p.support (lapCoeff p.z)
  let E := fun r => χ * polyPair p.support (lapCoeff p.z) (coeff H _ (X r - Z r w))
  have he (r) : B r - R r = E r := by
    unfold B cut R
    rw [← driftFunctional_cut H s (-(1/8)),driftFunctional_diff]
  have hx : MemLp X 8 (volume.restrict (Ioc 0 T)) :=
    time_cont_lp ((wickField_cont _ _ _ _ _ _).comp_continuousOn hc) T
  have hi := ((hx.sub hz).integrable (by norm_num)).norm.const_mul C
  have hu (r) : |E r| ≤ C * ‖X r - Z r w‖ := by
    unfold E C
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (polyPair_le _ _ _ _ _) (abs_nonneg _)
  have hm : AEStronglyMeasurable E (volume.restrict (Ioc 0 T)) :=
    (((polyPair_cont _ _).comp (continuous_pi (coeff_cont H _))).comp_aestronglyMeasurable
      (hx.sub hz).aestronglyMeasurable).const_mul χ
  have hiE : IntegrableOn E (Ioc 0 T) :=
    hi.mono' hm (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hu r)
  have hB : IntegrableOn B (Ioc 0 t) :=
    (((p.cut_cont H s D ν A χ j).comp_continuousOn hc).mono
      Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hR : IntegrableOn R (Ioc 0 t) := by
    have eq : R = B - E := funext fun r => by rw [Pi.sub_apply,← he,sub_sub_cancel]
    rw [eq]
    exact hB.sub (hiE.mono_set (Ioc_subset_Ioc le_rfl ht.2))
  rw [dist_comm,Real.dist_eq,drift,integrated,intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1,← integral_sub hB hR]
  simp only [he]
  refine abs_integral_le_integral_abs.trans ?_
  refine (setIntegral_mono_set hiE.abs (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ h => Ioc_subset_Ioc le_rfl ht.2 h)).trans ?_
  rw [← integral_const_mul]
  exact integral_mono hiE.abs hi hu

variable [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem remove_linear (Y : ℝ → W → Little H s) (Z : ℝ → W → Little H (-(1/8)))
    (D ν A T : ℝ) : RemoveDrift P Y Z D ν A 0 T := by
  intro p δ hδ
  have he (j) : discrepancy T δ (p.drift ν A 0 Y Z) (integrated Y (p.cut H s D ν A 0 j)) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro w ⟨t,_,ht⟩
    simp only [Probe.drift,integrated,Probe.cut,cutoffDrift,driftFunctional,
      driftTest,zero_mul,dist_self] at ht
    exact ht.not_ge hδ.le
  simp only [he,measureReal_empty]
  exact tendsto_const_nhds

set_option maxHeartbeats 300000 in
theorem SolutionWick.removeDrift {Y : FieldVersions H W}
    {F : Little H (-1) → Little H (-(1/8))}
    (h : SolutionWick P Y D 3 F) (hT : 0 ≤ T) (ν A χ : ℝ) :
    RemoveDrift P (Y.state zero_lt_one) (fun r w => F (Y.state zero_lt_one r w)) D ν A χ T := by
  haveI : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩
  intro p
  let C := |χ| * pairingCost (-(1/8)) p.support (lapCoeff p.z)
  have hc : 0 ≤ C := mul_nonneg (abs_nonneg _) (pairingCost_nonneg _ _ _)
  refine uniform_of_distance (h T hT).2 (mul_nonneg hc
    (show 0 ≤ timeCost T from ENNReal.toReal_nonneg)) ?_
  intro j
  filter_upwards [(h T hT).1] with w hw t ht
  have hu := p.drift_control (Y.state zero_lt_one) (fun r u => F (Y.state zero_lt_one r u))
    w ν A χ D j (Y.state_cont zero_lt_one w).continuousOn hw ht
  refine hu.trans ?_
  rw [mul_assoc C (timeCost T),mul_comm (timeCost T)]
  exact mul_le_mul_of_nonneg_left (l8_l1
    (X := wickField H (-1) (-(1/8)) D 3 j ∘ Y.base) (Y := F ∘ Y.base) (w := w)
    (time_cont_lp ((wickField_cont _ _ _ _ _ _).comp
      (Y.state_cont zero_lt_one w)).continuousOn T) hw) hc

end Kawasaki
