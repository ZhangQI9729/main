import Kawasaki.WeakLimit

/-! Closed-set criterion in real probabilities. These lemmas also
apply when the path space itself is not known to be separable. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {W : Type} [MeasurableSpace W]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {P : Measure W} [IsProbabilityMeasure P]
    {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ∀ n, Ω n → E} {Y : W → E}

theorem WeakLimit.on_closed (h : WeakLimit μ X P Y) {F : Set E} (hf : IsClosed F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (μ n).real (X n ⁻¹' F) ≤ P.real (Y ⁻¹' F) + ε := by
  have ht := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hf
  change limsup (fun n => (μ n).map (X n) F) atTop ≤ P.map Y F at ht
  rw [Measure.map_apply h.limit hf.measurableSet] at ht
  have hp : 0 < P.real (Y ⁻¹' F) + ε := add_pos_of_nonneg_of_pos measureReal_nonneg hε
  have he : P (Y ⁻¹' F) < ENNReal.ofReal (P.real (Y ⁻¹' F) + ε) := by
    exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hp).mpr (lt_add_of_pos_right _ hε))
  filter_upwards [eventually_lt_of_limsup_lt (ht.trans_lt he)] with n hn
  rw [Measure.map_apply (h.meas n) hf.measurableSet] at hn
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hp.le).mp hn.le

theorem weak_of_closed (hm : ∀ n, Measurable (X n)) (hy : Measurable Y)
    (h : ∀ F : Set E, IsClosed F → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, (μ n).real (X n ⁻¹' F) ≤ P.real (Y ⁻¹' F) + ε) :
    WeakLimit μ X P Y := by
  refine ⟨hm,hy,tendsto_of_forall_isClosed_limsup_real_le' (fun F hf => ?_)⟩
  change limsup (fun n => ((μ n).map (X n)).real F) atTop ≤ (P.map Y).real F
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_le_of_le
  · exact (isBoundedUnder_of (r := (· ≥ ·)) ⟨0,fun _ => measureReal_nonneg⟩).isCoboundedUnder_le
  filter_upwards [h F hf ε hε] with n hn
  rw [measureReal_def,measureReal_def,Measure.map_apply (hm n) hf.measurableSet,
    Measure.map_apply hy hf.measurableSet]
  exact hn

theorem small_thickening {F : Set E} (hf : IsClosed F) (hy : Measurable Y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ P.real (Y ⁻¹' Metric.thickening δ F) ≤ P.real (Y ⁻¹' F) + ε := by
  have ht := tendsto_measure_thickening_of_isClosed (μ := P.map Y)
    ⟨1,zero_lt_one,measure_ne_top _ _⟩ hf
  have he := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  obtain ⟨δ,hd,hδ⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    (he.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε)))).exists
  refine ⟨δ,hd,?_⟩
  simpa only [mem_Iic,Function.comp_apply,Measure.map_apply hy Metric.isOpen_thickening.measurableSet,
    Measure.map_apply hy hf.measurableSet,measureReal_def] using hδ

end Kawasaki
