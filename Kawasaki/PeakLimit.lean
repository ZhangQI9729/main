import Kawasaki.Doob

/-! A pathwise uniform approximation controls the actual maximum,
and the moment bound passes through almost sure convergence. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω}

theorem limit_moment_ae {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ}
    (hm : ∀ n, Measurable (f n)) (hp : ∀ n w, 0 ≤ f n w) (hi : ∀ n, Integrable (f n) μ)
    (hu : ∀ n, (∫ w, f n w ∂μ) ≤ C) (hl : ∀ᵐ w ∂μ, Tendsto (fun n => f n w) atTop (𝓝 (g w))) :
    Integrable g μ ∧ (∫ w, g w ∂μ) ≤ C := by
  obtain ⟨s,hs,hms,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hl)
  have ha : ∀ᵐ w ∂μ, w ∉ s := by simpa [ae_iff]
    using hn
  have he (k : Ω → ℝ) : sᶜ.indicator k =ᵐ[μ] k := ha.mono fun _ hw => Set.indicator_of_mem hw _
  have hl' : ∀ w, Tendsto (fun n => sᶜ.indicator (f n) w) atTop (𝓝 (sᶜ.indicator g w)) := by
    intro w
    by_cases hw : w ∈ s
    · simp [hw]
    simp only [Set.indicator_of_mem (show w ∈ sᶜ from hw)]
    exact of_not_not fun hu => hw (hs hu)
  obtain ⟨hi',hu'⟩ := limit_moment (fun n => (hm n).indicator hms.compl)
    (fun n w => Set.indicator_nonneg (fun w _ => hp n w) w) (fun n => (hi n).indicator hms.compl)
    (fun n => (integral_congr_ae (he (f n))).le.trans (hu n)) hl'
  exact ⟨hi'.congr (he g),(integral_congr_ae (he g)).symm.le.trans hu'⟩

theorem peak_approx {a b : ℝ} {M : ℕ → ℝ → Ω → ℝ} {N : ℝ → Ω → ℝ} {w : Ω}
    (hab : a ≤ b) (hr : ∀ n, RegularOn (M n) a b) {D : ℕ → ℝ}
    (hd : Tendsto D atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc a b, |M n t w - N t w| ≤ D n) :
    Tendsto (fun n => peak (M n) a b w) atTop (𝓝 (peak N a b w)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [he,hd.eventually (gt_mem_nhds hε)] with n hn hne
  have hh (t) (ht : t ∈ Set.Icc a b) := abs_sub_le_iff.mp
    ((abs_abs_sub_abs_le _ _).trans (hn t ht))
  have hu (t) (ht : t ∈ Set.Icc a b) : |N t w| ≤ D n + peak (M n) a b w :=
    sub_le_iff_le_add.mp (hh t ht).2 |>.trans (add_le_add_right ((hr n).le_peak ht w) _)
  have hb : BddAbove (Set.range fun t : Set.Icc a b => |N t w|) :=
    ⟨_,Set.forall_mem_range.mpr fun t => hu _ t.property⟩
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨?_,sub_le_iff_le_add.mpr (peak_le hab hu)⟩) hne
  apply sub_le_iff_le_add.mpr
  apply peak_le hab
  intro t ht
  exact (sub_le_iff_le_add.mp (hh t ht).1).trans
    (add_le_add_right (le_ciSup hb (⟨t,ht⟩ : Set.Icc a b)) _)

end Kawasaki
