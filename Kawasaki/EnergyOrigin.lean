import Kawasaki.EnergyRestricted

/-! The initial subprobability of an invariant event is itself invariant. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {σ : ℝ} {Q : Measure (Noise T)} {B : RealMode → ℝ → W → ℝ}
  {x y z : Phase} {w u : Noise T} {L : ℝ}
open scoped BoundedContinuousFunction
variable {X : ℝ → W → Phase} {E : Evolution H M D ν A χ σ T}
  {μ : Measure Phase} {Φ : ProbabilityMeasure Spectrum}
open scoped symmDiff
variable {R : Measure Timeline} {δ r u : ℝ≥0} {J : Finset ℝ≥0}
  {F : Family H M D ν A χ σ} {S B₀ : Set Timeline}
variable {f : Timeline → ℝ} {g : Trajectory T → ℝ}
  [IsProbabilityMeasure P]

theorem terminal_observable (δ : ℝ≥0) (h : Phase →ᵇ ℝ) :
    Observable δ.val (fun x => h (x δ)) (fun q => h (q ⟨δ,δ.property,le_rfl⟩)) ‖h‖ :=
  ⟨h.continuous.measurable.comp (measurable_pi_apply _),
    h.continuous.measurable.comp (continuous_eval_const _).measurable,
    fun _ => h.norm_coe_le_norm _,fun _ => h.norm_coe_le_norm _,
    fun _ _ he => congrArg h (he ⟨δ,δ.property,le_rfl⟩)⟩

theorem origin_invariant (h : F.Realizes P 𝓕 X)
    (hm : ∀ t, 0 ≤ t → Measurable[𝓕 t] (X t)) (hr : ReversibleLaw P X)
    (hδ : 0 < δ) (hS : MeasurableSet S) (hi : advance δ ⁻¹' S = S) :
    F.kernel δ ∘ₘ origin (P.map (timeline X)) S = origin (P.map (timeline X)) S := by
  let R := P.map (timeline X)
  let E := F.atTime δ δ.property
  apply law_ext
  intro b
  have he := (h δ δ.property).origin_mean hm hr hδ hS hi (terminal_observable δ b)
  rw [kernel_test (b.integrable _)]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => E.test b.continuous.measurable x))
    (he.symm.trans ?_)
  rw [origin,integral_map (measurable_pi_apply 0).aemeasurable b.continuous.aestronglyMeasurable]
  have hv := setIntegral_map (μ := R) hS
    (b.continuous.measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable
    (advance_meas δ).aemeasurable
  rw [(advance_preserving hr δ).map_eq,hi] at hv
  simp only [Function.comp_apply,advance,add_zero] at hv
  exact hv.symm

def UniqueFinite (κ : Kernel Phase Phase) (μ : Measure Phase) :=
  ∀ η : Measure Phase, IsFiniteMeasure η → κ ∘ₘ η = η → η = η univ • μ

theorem UniqueFinite.prob {κ : Kernel Phase Phase} (h : UniqueFinite κ μ)
    {η : Measure Phase} [IsProbabilityMeasure η] (hi : κ ∘ₘ η = η) : η = μ := by
  simpa only [measure_univ,one_smul] using h η inferInstance hi

omit [IsProbabilityMeasure P] in
theorem origin_univ (hr : ReversibleLaw P X) :
    origin (P.map (timeline X)) univ = P.map (X 0) := by
  rw [origin,Measure.restrict_univ,Measure.map_map (measurable_pi_apply _) (timeline_meas hr)]
  rfl

theorem origin_unique (h : F.Realizes P 𝓕 X)
    (hm : ∀ t, 0 ≤ t → Measurable[𝓕 t] (X t)) (hr : ReversibleLaw P X)
    (hδ : 0 < δ) (hS : MeasurableSet S) (hi : advance δ ⁻¹' S = S)
    (hu : UniqueFinite (F.kernel δ) (P.map (X 0))) :
    origin (P.map (timeline X)) S =
      P.map (timeline X) S • origin (P.map (timeline X)) univ := by
  rw [origin_univ hr]
  have he := hu _ inferInstance (origin_invariant h hm hr hδ hS hi)
  have hb : origin (P.map (timeline X)) S univ = P.map (timeline X) S := by
    rw [origin,Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply MeasurableSet.univ,univ_inter]
  rwa [hb] at he

end Kawasaki.Energy

