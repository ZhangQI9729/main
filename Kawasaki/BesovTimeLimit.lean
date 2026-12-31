import Kawasaki.BesovTimeInclusion

/-! Convergence in probability in either time space is equivalent for the smooth approximants. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} (H : Cutoff ρ) (s : ℝ)

variable {W : Type} [MeasurableSpace W] {P : Measure W}
    {τ : Measure ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem intoFullTime_limit {X : ℕ → W → Lp (Little H s) p τ} {Y : W → Lp (Full ρ s) p τ} :
    TendstoInMeasure P (fun n => intoFullTime H s τ p ∘ X n) atTop Y ↔
      ∃ Z : W → Lp (Little H s) p τ, Y =ᵐ[P] intoFullTime H s τ p ∘ Z ∧
        TendstoInMeasure P X atTop Z := by
  have he (Z : W → Lp (Little H s) p τ) :
      TendstoInMeasure P (fun n => intoFullTime H s τ p ∘ X n) atTop (intoFullTime H s τ p ∘ Z)
        ↔ TendstoInMeasure P X atTop Z := by
    simp only [tendstoInMeasure_iff_dist,Function.comp_apply,
      (intoFullTime_isometry H s τ p).dist_eq]
  constructor
  · intro hy
    obtain ⟨u,_,hu⟩ := hy.exists_seq_tendsto_ae
    let Z := Function.invFun (intoFullTime H s τ p) ∘ Y
    have hz : Y =ᵐ[P] intoFullTime H s τ p ∘ Z := by
      filter_upwards [hu] with w hw
      exact (Function.invFun_eq ((intoFullTime_closed H s τ p).mem_of_tendsto hw
        (Eventually.of_forall fun _ => Set.mem_range_self _))).symm
    exact ⟨Z,hz,(he Z).mp (hy.congr (fun _ => EventuallyEq.rfl) hz)⟩
  rintro ⟨Z,hz,hz'⟩
  exact ((he Z).mpr hz').congr (fun _ => EventuallyEq.rfl) hz.symm

local instance : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩

theorem wick_full_equiv {D : ℝ → W → TorusDist.ClassicalDual} (c T : ℝ) (q : ℕ) :
    (∃ Y, TendstoInMeasure P (fun J => intoFullTime H (-(1/8)) (Comparison.timeLaw T) 8 ∘
      asTimeLp (Comparison.timeLaw T) 8 (dualCut H D c q J)) atTop Y) ↔
    ∃ Z : WickClass H W T, LimitsInTime P D c T q Z := by
  constructor
  · rintro ⟨Y,hY⟩
    obtain ⟨Z,_,hz⟩ := (intoFullTime_limit H _).mp hY
    exact ⟨Z,hz⟩
  rintro ⟨Z,hZ⟩
  exact ⟨_,(intoFullTime_limit H _).mpr ⟨Z,EventuallyEq.rfl,hZ⟩⟩

end Kawasaki

