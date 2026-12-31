import Kawasaki.RealWindowProblem
import Kawasaki.Conservation

/-! Definition def:martingale on a single full event for every exponent and every horizon. Only the initial mass is needed. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual} {q : ℕ} {c : ℝ}
local instance : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩

theorem def_martingale_iff (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) :
    MartingaleProblem H P 𝓕 D M a d ν A χ ↔
    (∀ t, 0 ≤ t → Measurable[𝓕 t] (D t)) ∧
    (∀ᵐ w ∂P, ∀ s : ℝ, 0 < s → ∃ f : C(Ici (0:ℝ),Little H (-s)),
      ∀ t, classical (fromLittle H s (f t)) = D t w) ∧
    (∀ᵐ w ∂P, ∀ t, 0 ≤ t → (D t w).real) ∧
    (∀ᵐ w ∂P, (D 0 w).eval (basis 0) = M) ∧
    ∀ T, 0 ≤ T → ∃ U V : WickClass H W T, (0 < χ →
      RealLimitsInTime P D (wickScale a d ν) T 2 false U ∧
      RealLimitsInTime P D (wickScale a d ν) T 3 false V) ∧
      DualIdentities P 𝓕 D (WickClass.values V) a d ν A χ T := by
  constructor
  · intro h
    have hm (t) (ht : 0 ≤ t) := (h t ht).adapted t ⟨ht,le_rfl⟩
    have hr : AERegular H P D := fun s hs T ht => (h T ht).regular s hs
    obtain ⟨Y,he⟩ := hr.versions (fun t ht => (hm t ht).mono (𝓕.le t) le_rfl)
    refine ⟨hm,?_,?_,(h 0 le_rfl).mass.mono fun _ hw => (hw 0 ⟨le_rfl,le_rfl⟩).2,
      fun T ht => ((window_problem_real ha hd hν ht).mp (h T ht)).2.2.2⟩
    · filter_upwards [he] with w hw s hs
      refine ⟨⟨fun t => Y.state hs t w,(Y.state_cont hs w).comp continuous_subtype_val⟩,fun t => ?_⟩
      change classical (fromLittle H s (Y.state hs t w)) = _
      rw [Y.state_eq _ t.property,Y.from_asDual hs t.property,hw t t.property]
    filter_upwards [ae_all_iff.mpr fun n : ℕ => (h n (Nat.cast_nonneg n)).mass] with w hw t ht
    exact (hw ⌈t⌉₊ t ⟨ht,Nat.le_ceil t⟩).1
  rintro ⟨hm,hr,he,h0,h⟩ T ht
  apply (window_problem_real ha hd hν ht).mpr
  have hu := he.mono fun _ hw t (hr : t ∈ Icc 0 T) => hw t hr.1
  obtain ⟨U,V,hW,hI⟩ := h T ht
  refine ⟨fun _ hr => hm _ hr.1,?_,?_,U,V,hW,hI⟩
  · intro s hs
    filter_upwards [hr] with w hw
    obtain ⟨f,hf⟩ := hw s hs
    let g : C(Window T,Ici (0:ℝ)) :=
      ⟨fun u => ⟨u,u.property.1⟩,continuous_subtype_val.subtype_mk _⟩
    exact ⟨f.comp g,fun t => hf (g t)⟩
  filter_upwards [hu,hI.preserves_mass ht hu h0] with w hw hx t ht'
  exact ⟨hw t ht',hx t ht'⟩

end Kawasaki

