import Kawasaki.OriginalPast

/-! Approach from rational times on the left to obtain an indistinguishable version. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} {𝓕 : Filtration ℝ m}
    {T t : ℝ} {f : W → ℝ} {A : ℝ → W → ℝ}

theorem augmentedPast.continuous_original (hz : A 0 = 0)
    (ha : ∀ t ∈ Icc 0 T, Measurable[augmentedPast P 𝓕 t] (A t))
    (hc : ∀ᵐ w ∂P, ContinuousOn (fun t => A t w) (Icc 0 T)) :
    ∃ B, AdaptedVersion P 𝓕 T A B := by
  classical
  have hr (t : ℝ) (_ht : t ∈ Icc 0 T) (n : ℕ) :
      ∃ q : ℚ, t - 1/((n:ℝ)+1) < ↑q ∧ (q:ℝ) < t :=
    exists_rat_btwn (sub_lt_self _ (by positivity))
  let R := {q : ℚ // max 0 (q:ℝ) ≤ T}
  let u (r : R) : ℝ := max 0 (r.val:ℝ)
  have hu (r : R) : u r ∈ Icc 0 T := ⟨le_max_left _ _,r.property⟩
  choose G hm he using fun r => original (ha _ (hu r))
  have hv (t) (ht : t ∈ Icc 0 T) :
      ∃ B, Measurable[𝓕 t] B ∧ ∀ w, ContinuousOn (fun s => A s w) (Icc 0 T) →
        (∀ r, G r w = A (u r) w) → B w = A t w := by
    choose q hq hq' using hr t ht
    let r (n : ℕ) : R := ⟨q n,max_le (ht.1.trans ht.2) ((hq' n).le.trans ht.2)⟩
    have hb (n) : u (r n) ≤ t := max_le ht.1 (hq' n).le
    have hs : Tendsto (fun n => u (r n)) atTop (𝓝[Icc 0 T] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_,Eventually.of_forall fun n => hu _⟩
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds
        (fun n => (hq n).le.trans (le_max_right 0 _)) hb
      simpa using (tendsto_const_nhds (x := t)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    let B (w) := limUnder atTop (fun n => G (r n) w)
    refine ⟨B,?_,fun w hw hw' => ?_⟩
    · letI := 𝓕 t
      exact (StronglyMeasurable.limUnder (l := atTop) (f := fun n => G (r n))
        (fun n => ((hm (r n)).mono (𝓕.mono (hb n)) le_rfl).stronglyMeasurable)).measurable
    · unfold B
      simp only [hw']
      exact ((hw t ht).tendsto.comp hs).limUnder_eq
  choose V hV hv' using hv
  let B (t : ℝ) := if ht : t ∈ Icc 0 T ∧ t ≠ 0 then V t ht.1 else 0
  have he' : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, B t w = A t w := by
    filter_upwards [hc,ae_all_iff.mpr he] with w hw he t ht
    by_cases ht' : t = 0
    · simp [B,ht',hz]
    rw [show B t = V t ht from dif_pos ⟨ht,ht'⟩]
    exact hv' _ ht _ hw he
  refine ⟨B,by simp [B],fun t ht => ?_,?_,he'⟩
  · by_cases ht' : t = 0
    · simp [B,ht']
      exact measurable_const
    rw [show B t = V t ht from dif_pos ⟨ht,ht'⟩]
    exact hV _ _
  filter_upwards [he',hc] with w hw hw'
  exact hw'.congr hw

end Kawasaki

