import Kawasaki.DistributionWindow

/-! Transfer a single interval without assuming a global solution, paths, or Wick limits beyond the interval. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}

omit [IsProbabilityMeasure P] in
theorem dualCut_eq (he : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, Y.asDual t w = D t w)
    (c : ℝ) (q J : ℕ) : asTimeLp (timeLaw T) 8 (dualCut H D c q J) =ᵐ[P]
      asTimeLp (timeLaw T) 8 (wickField H (-1) (-(1/8)) c q J ∘ Y.base) := by
  filter_upwards [he] with w hw
  have hi : MemLp (fun t => (wickField H (-1) (-(1/8)) c q J ∘ Y.base) (w,t)) 8 (timeLaw T) :=
    time_cont_lp ((wickField_cont _ _ _ _ _ _).comp (Y.state_cont zero_lt_one w)).continuousOn T
  have hx : (fun t => dualCut H D c q J (w,t)) =ᵐ[timeLaw T]
      (fun t => (wickField H (-1) (-(1/8)) c q J ∘ Y.base) (w,t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [dualCut,max_eq_right ht.1.le,← hw t (Ioc_subset_Icc_self ht),FieldVersions.asDual,
      Function.comp_apply,Homeomorph.symm_apply_apply,modes_little H zero_le_one]
    rfl
  have hj := MemLp.ae_eq hx.symm hi
  rw [asTimeLp_eq hj,asTimeLp_eq hi]
  exact Lp.ext (hj.coeFn_toLp.trans (hx.trans hi.coeFn_toLp.symm))

omit [IsProbabilityMeasure P] in
theorem DualWickOn.transfer {c : ℝ} {q : ℕ} (h : DualWickOn P D c T q G)
    (he : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, Y.asDual t w = D t w) : WickOn P Y c T q G := by
  exact ⟨h.1,h.2.1,TendstoInMeasure.congr (dualCut_eq he c q) EventuallyEq.rfl h.2.2⟩

theorem DistributionWindow.lift (h : DistributionWindow P 𝓕 D M a d ν A χ T G L)
    (ht : 0 ≤ T) (hc : 0 ≤ χ) :
    ∃ Y : FieldVersions H W, (∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, Y.asDual t w = D t w) ∧
      WindowSolution P (augmentedPast P 𝓕) Y M a d ν A χ T G L ∧
      ∀ᵐ w ∂P, ∀ p : Probe, ∀ t ∈ Icc 0 T,
        p.distributionMP ν A χ D L t w = processMP Y L ν A χ p t w := by
  obtain ⟨Y,he⟩ := h.versions ht
  have he' : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, Y.asDual t w = D t w := by
    filter_upwards [he] with w hw t hu
    rw [hw _ hu.1,clipTime_eq hu]
  have hm := Y.mass_of_dual (D := fun t => D (clipTime T t)) he
    (h.mass.mono fun _ hw t _ => hw _ (clipTime_mem ht t))
  have hr : ∀ᵐ w ∂P, ∀ t, RealSpectrum (coeff H (-1) (Y.state zero_lt_one t w)) :=
    hm.mono fun _ hu t => (hu _ (le_max_left 0 t) _ zero_lt_one).2
  have hw (hn : χ ≠ 0) := h.wick (hc.lt_of_ne hn.symm)
  have hg (hn : χ ≠ 0) := (hw hn).2.transfer he'
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht⟩
  refine ⟨Y,he',⟨(coeff_embedding H _).measurable.comp (Y.augmented le_rfl
    (he'.mono fun _ hw => hw _ h0) (h.adapted 0 h0)),hm.mono fun _ hu _ _ =>
      hu _ (le_max_left _ _) _ rough_pos,fun hn => ⟨(hw hn).1.transfer he',hg hn⟩,
    h.identities.transfer he' hr hg⟩,?_⟩
  filter_upwards [he',weak_eq_on (ν := ν) (A := A) hr hg] with w hw hw' p t hu
  exact (p.distribution_congr hu hw).trans (hw' p t hu)

end Kawasaki

