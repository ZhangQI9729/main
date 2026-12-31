import Kawasaki.RowPastMax

/-! Measurability of the supremum over the entire half-line and domination in Lᵖ. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {M : ℝ → Ω → ℝ} {U : ℝ → ℝ → Ω → ℝ} {w : Ω} {t a T C : ℝ}

theorem pastPeak_measurable (hm : ∀ t ≤ T, AEStronglyMeasurable (M t) μ)
    (hb : ∀ᵐ w ∂μ, PastBounded M T w)
    (hr : ∀ᵐ w ∂μ, ∀ t < T, ContinuousWithinAt (fun r => M r w) (Set.Ici t) t) :
    AEStronglyMeasurable (pastPeak M T) μ := by
  let D := insert T (Set.Iic T ∩ Set.range ((↑) : ℚ → ℝ))
  have hD : D.Countable :=
    ((Set.countable_range _).mono (Set.inter_subset_right (s := Set.Iic T))).insert T
  have hT : D ⊆ Set.Iic T := Set.insert_subset Set.self_mem_Iic Set.inter_subset_left
  letI : Countable D := hD.to_subtype
  letI : Nonempty D := ⟨⟨T,Set.mem_insert _ _⟩⟩
  have hg : AEMeasurable (fun w => ⨆ t : D, |M t w|) μ :=
    AEMeasurable.iSup fun t => (hm _ (hT t.property)).aemeasurable.abs
  apply hg.aestronglyMeasurable.congr
  filter_upwards [hb,hr] with w hw hw'
  have hi (t : D) : |M t w| ≤ pastPeak M T w := hw.le (hT t.property)
  have hu : BddAbove (Set.range fun t : D => |M t w|) :=
    ⟨_,Set.forall_mem_range.mpr hi⟩
  refine le_antisymm (ciSup_le hi) (pastPeak_le fun t ht => ?_)
  rcases ht.eq_or_lt with rfl|ht'
  · exact le_ciSup hu (⟨t,Set.mem_insert _ _⟩ : D)
  by_contra! hlt
  have he := (hw' t ht').abs.eventually (lt_mem_nhds hlt)
  obtain ⟨u,hu',hv⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp he
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min ht' hu')
  have hd : (q:ℝ) ∈ D := Set.mem_insert_of_mem _ ⟨(lt_min_iff.mp hq').1.le,q,rfl⟩
  exact (le_ciSup hu (⟨q,hd⟩ : D)).not_gt (hv ⟨hq.le,(lt_min_iff.mp hq').2⟩)

theorem past_dominate {g f : Ω → ℝ} (hi : MemLp g p μ)
    (hm : AEStronglyMeasurable f μ) (hb : ∀ᵐ w ∂μ, |f w| ≤ g w) :
    MemLp f p μ ∧ lpNorm f p μ ≤ lpNorm g p μ := by
  have he : eLpNorm f p μ ≤ eLpNorm g p μ :=
    eLpNorm_mono_ae_real (hb.mono fun w hw => by rwa [norm_eq_abs])
  rw [← toReal_eLpNorm hm,← toReal_eLpNorm hi.aestronglyMeasurable]
  exact ⟨⟨hm,he.trans_lt hi.2⟩,ENNReal.toReal_mono hi.2.ne he⟩

theorem pastPeak_dominate {g : Ω → ℝ} (hi : MemLp g p μ)
    (hm : ∀ t ≤ T, AEStronglyMeasurable (M t) μ)
    (hr : ∀ᵐ w ∂μ, ∀ t < T, ContinuousWithinAt (fun r => M r w) (Set.Ici t) t)
    (hb : ∀ᵐ w ∂μ, ∀ t ≤ T, |M t w| ≤ g w) :
    (∀ᵐ w ∂μ, PastBounded M T w) ∧ MemLp (pastPeak M T) p μ ∧
    lpNorm (pastPeak M T) p μ ≤ lpNorm g p μ := by
  have he : ∀ᵐ w ∂μ, PastBounded M T w := hb.mono fun _ hw => ⟨_,hw⟩
  refine ⟨he,past_dominate hi (pastPeak_measurable hm he hr) ?_⟩
  filter_upwards [he,hb] with w hw hw'
  rw [abs_of_nonneg hw.nonneg]; exact pastPeak_le hw'

end Kawasaki

