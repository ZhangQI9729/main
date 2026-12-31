import Kawasaki.RowMaximal

/-! The actual path supremum on a left half-line, including the endpoint. Truncated maximal bounds pass to it by Fatou. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω : Type} 
    {M : ℝ → Ω → ℝ} {U : ℝ → ℝ → Ω → ℝ} {w : Ω} {t a T C : ℝ}

def pastPeak (M : ℝ → Ω → ℝ) (T : ℝ) (w : Ω) := ⨆ t : Set.Iic T, |M t w|

def PastBounded (M : ℝ → Ω → ℝ) (T : ℝ) (w : Ω) :=
  ∃ C : ℝ, ∀ t ≤ T, |M t w| ≤ C

theorem PastBounded.le (hb : PastBounded M T w) (ht : t ≤ T) :
    |M t w| ≤ pastPeak M T w := by
  obtain ⟨C,hc⟩ := hb
  exact le_ciSup (f := fun s : Set.Iic T => |M s w|)
    ⟨C,Set.forall_mem_range.mpr fun s => hc s s.property⟩ (⟨t,ht⟩ : Set.Iic T)

theorem pastPeak_le (hb : ∀ t ≤ T, |M t w| ≤ C) : pastPeak M T w ≤ C :=
  ciSup_le fun t => hb _ t.property

theorem PastBounded.nonneg (hb : PastBounded M T w) : 0 ≤ pastPeak M T w :=
  (abs_nonneg _).trans (hb.le le_rfl)

theorem PastBounded.mono (hb : PastBounded M T w) (ht : t ≤ T) :
    PastBounded M t w ∧ pastPeak M t w ≤ pastPeak M T w :=
  have he : ∀ r ≤ t, |M r w| ≤ pastPeak M T w := fun _ hr => hb.le (hr.trans ht)
  ⟨⟨_,he⟩,pastPeak_le he⟩

theorem PastBounded.vanish (hb : PastBounded M T w)
    (hv : Tendsto (fun t => M t w) atBot (𝓝 0)) :
    Tendsto (fun t => pastPeak M t w) atBot (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun r hr => (eventually_le_atBot T).mono fun t ht =>
    hr.trans_le (hb.mono ht).1.nonneg,fun r hr => ?_⟩
  obtain ⟨d,hd,hd'⟩ := exists_between hr
  have he := hv.abs
  rw [abs_zero] at he
  obtain ⟨a,ha⟩ := eventually_atBot.1 (he.eventually (gt_mem_nhds hd))
  exact (eventually_le_atBot a).mono fun _ ht =>
    lt_of_le_of_lt (pastPeak_le fun _ h => (ha _ (h.trans ht)).le) hd'

theorem peak_to_past (hr : ∀ a ≤ T, RegularOn (U a) a T)
    (hv : Tendsto (fun t => M t w) atBot (𝓝 0))
    {D : ℝ → ℝ} (hd : Tendsto D atBot (𝓝 0))
    (he : ∀ a ≤ T, ∀ t ∈ Set.Icc a T, |U a t w - M t w| ≤ D a) :
    PastBounded M T w ∧
    Tendsto (fun a => peak (U a) a T w) atBot (𝓝 (pastPeak M T w)) := by
  have hb : PastBounded M T w := by
    obtain ⟨r,hs⟩ := eventually_atBot.mp (hv.abs.eventually
      (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1)))
    let a := min r T
    have ha : a ≤ T := min_le_right _ _
    refine ⟨max 1 (D a + peak (U a) a T w),fun t ht => ?_⟩
    rcases le_total t a with h|h
    · exact le_max_of_le_left (hs _ (h.trans (min_le_left _ _))).le
    apply le_max_of_le_right
    have hu := (hr a ha).le_peak ⟨h,ht⟩ w
    linarith [(abs_sub_le_iff.mp ((abs_abs_sub_abs_le _ _).trans (he a ha t ⟨h,ht⟩))).2]
  refine ⟨hb,tendsto_order.mpr ⟨fun r h => ?_,fun r h => ?_⟩⟩
  · obtain ⟨t,ht⟩ := exists_lt_of_lt_ciSup h
    filter_upwards [eventually_le_atBot (t:ℝ),
      hd.eventually (gt_mem_nhds (sub_pos.mpr ht))] with a ha he'
    have ha' := ha.trans t.property
    have hu := (hr a ha').le_peak ⟨ha,t.property⟩ w
    have hh := (abs_sub_le_iff.mp ((abs_abs_sub_abs_le _ _).trans
      (he a ha' t ⟨ha,t.property⟩))).2
    change D a < |M t w| - r at he'
    linarith
  filter_upwards [eventually_le_atBot T,hd.eventually (gt_mem_nhds (sub_pos.mpr h))] with a ha he'
  apply lt_of_le_of_lt (b := D a + pastPeak M T w) _ (by linarith)
  apply peak_le ha
  intro t ht
  have hh := (abs_sub_le_iff.mp ((abs_abs_sub_abs_le _ _).trans (he a ha t ht))).1
  linarith [hb.le ht.2]

variable [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}

theorem past_lp_limit {f : ℝ → Ω → ℝ} {g : Ω → ℝ}
    (hi : ∀ a ≤ T, MemLp (f a) p μ ∧ lpNorm (f a) p μ ≤ C)
    (hl : ∀ᵐ w ∂μ, Tendsto (fun a => f a w) atBot (𝓝 (g w))) :
    MemLp g p μ ∧ lpNorm g p μ ≤ C := by
  have hm a := (hi (min a T) (min_le_right _ _)).1.aestronglyMeasurable
  have he : ∀ᵐ w ∂μ, Tendsto (fun a => f (min a T) w) atBot (𝓝 (g w)) := by
    filter_upwards [hl] with w hw
    apply hw.congr'
    filter_upwards [eventually_le_atBot T] with a ha
    rw [min_eq_left ha]
  have hg := aestronglyMeasurable_of_tendsto_ae atBot hm he
  have hb : eLpNorm g p μ ≤ ENNReal.ofReal C := by
    apply Lp.eLpNorm_le_of_ae_tendsto _ hm he
    exact Eventually.of_forall fun a => by
      obtain ⟨hf,h⟩ := hi (min a T) (min_le_right _ _)
      rw [← ofReal_lpNorm hf]; exact ENNReal.ofReal_le_ofReal h
  rw [← toReal_eLpNorm hg]
  exact ⟨⟨hg,hb.trans_lt ENNReal.ofReal_lt_top⟩,
    ENNReal.toReal_le_of_le_ofReal (lpNorm_nonneg.trans (hi T le_rfl).2) hb⟩

end Kawasaki

