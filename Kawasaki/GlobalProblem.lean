import Kawasaki.WindowProblem

/-! No joint version or compatibility across terminal times is part of the hypotheses of the global problem. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}
local instance : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩


theorem MartingaleProblem.realize (h : MartingaleProblem H P 𝓕 D M a d ν A χ)
    (hc : 0 ≤ χ) : ∃ G L : W × ℝ → Rough H, DistributionSolution P 𝓕 D M a d ν A χ G L := by
  have ha (t) (ht : 0 ≤ t) := (h t ht).adapted t ⟨ht,le_rfl⟩
  have hr : AERegular H P D := fun s hs T ht => (h T ht).regular s hs
  have hm : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → (D t w).real ∧ (D t w).eval (basis 0) = M := by
    filter_upwards [ae_all_iff.mpr fun n : ℕ => (h n (Nat.cast_nonneg n)).mass] with w hw t ht
    exact hw ⌈t⌉₊ t ⟨ht,Nat.le_ceil t⟩
  choose U V hw hi using fun T ht => (h T ht).equation
  rcases hc.eq_or_lt with h0 | hp
  · have hn : ¬ 0 < χ := h0.ge.not_gt
    exact ⟨0,0,ha,hr,hm,fun hp => (hn hp).elim,fun T ht =>
      (hi T ht).change_version (fun hp => (hn hp).elim) h0.le⟩
  obtain ⟨Y,he⟩ := hr.versions fun t ht => (ha t ht).mono (𝓕.le t) le_rfl
  obtain ⟨G,hg,_⟩ := LimitsInTime.all_windows (Z := U) (fun T ht => (hw T ht hp).1) he
  obtain ⟨L,hl,hl'⟩ := LimitsInTime.all_windows (Z := V) (fun T ht => (hw T ht hp).2) he
  exact ⟨G,L,ha,hr,hm,fun _ => ⟨hg,hl⟩,fun T ht =>
    (hi T ht).change_version (fun _ => hl' T ht) hp.le⟩

theorem problem_iff (hc : 0 ≤ χ) :
    MartingaleProblem H P 𝓕 D M a d ν A χ ↔
      ∃ G L : W × ℝ → Rough H, DistributionSolution P 𝓕 D M a d ν A χ G L :=
  ⟨fun h => h.realize hc,fun ⟨_,_,h⟩ _ ht => (h.window ht).problem hc⟩

theorem MartingaleSolution.problem (h : MartingaleSolution P 𝓕 Y M a d ν A χ G L) (hc : 0 ≤ χ) :
    MartingaleProblem H P 𝓕 Y.asDual M a d ν A χ :=
  (problem_iff hc).mpr ⟨G,L,h.distribution⟩

end Kawasaki

