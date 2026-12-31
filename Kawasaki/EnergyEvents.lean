import Kawasaki.EnergyTimeline

/-! Approximation of a shift-invariant event by finite observations. -/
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
variable [IsFiniteMeasure R] {f : Timeline → ℝ}

theorem cylinder_meas (h : S ∈ measurableCylinders (fun _ : ℝ≥0 => Phase)) :
    MeasurableSet S := by
  obtain ⟨J,B,hB,rfl⟩ := (mem_measurableCylinders _).mp h
  exact (Finset.measurable_restrict J) hB

theorem cylinder_approx (R : Measure Timeline) [IsFiniteMeasure R] (hS : MeasurableSet S)
    {ε : ℝ} (hp : 0 < ε) : ∃ B ∈ measurableCylinders (fun _ : ℝ≥0 => Phase),
      R.real (B ∆ S) < ε := by
  obtain ⟨B,hB,he⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := R) (isSetRing_measurableCylinders (α := fun _ : ℝ≥0 => Phase))
    ⟨{univ},countable_singleton _,singleton_subset_iff.mpr (univ_mem_measurableCylinders _),
      by simp⟩ generateFrom_measurableCylinders.symm hS (ENNReal.ofReal_pos.mpr hp)
  exact ⟨B,hB,ENNReal.toReal_lt_of_lt_ofReal he⟩

theorem event_error (R : Measure Timeline) [IsFiniteMeasure R] (hS : MeasurableSet S)
    (hB : MeasurableSet B₀) (hf : Measurable f) (hk : ∀ x, ‖f x‖ ≤ K) :
    ‖(∫ x in B₀, f x ∂R) - ∫ x in S, f x ∂R‖ ≤ K * R.real (B₀ ∆ S) := by
  let g (x) := B₀.indicator f x - S.indicator f x
  have he : (B₀ ∆ S).indicator g = g := by
    funext x
    by_cases hb : x ∈ B₀ <;> by_cases hs : x ∈ S <;>
      simp [g,mem_symmDiff,hb,hs]
  have hi : Integrable f R := Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ hk)
  have hu : (∫ x in B₀, f x ∂R) - ∫ x in S, f x ∂R = ∫ x in B₀ ∆ S, g x ∂R := by
    rw [← integral_indicator hB,← integral_indicator hS,← integral_indicator (hB.symmDiff hS),
      he,← integral_sub (hi.indicator hB) (hi.indicator hS)]
  rw [hu]
  apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
  intro x hx
  rcases mem_symmDiff.mp hx with ⟨hb,hs⟩|⟨hs,hb⟩ <;> simpa [g,hb,hs] using hk x

theorem invariant_orthogonal (hδ : 0 < δ) (hS : MeasurableSet S) (hi : advance δ ⁻¹' S = S)
    (hp : ∀ r, MeasurePreserving (advance r) R R)
    (hf : Measurable f) (hk : ∀ x, ‖f x‖ ≤ K)
    (he : ∀ B ∈ measurableCylinders (fun _ : ℝ≥0 => Phase), ∃ r : ℝ≥0, ∀ u ≥ r,
      (∫ x in B, f (advance u x) ∂R) = 0) :
    (∫ x in S, f x ∂R) = 0 := by
  by_contra hz
  have hk' : 0 < K+1 := by linarith [norm_nonneg (f 0),hk 0]
  obtain ⟨B,hB,hε⟩ := cylinder_approx R hS (div_pos (norm_pos_iff.mpr hz) hk')
  obtain ⟨r,hr⟩ := he B hB
  obtain ⟨n,hn⟩ := exists_nat_gt (r/δ)
  have hv := hr (n*δ) ((div_lt_iff₀ hδ).mp hn).le
  have ha := event_error R hS (cylinder_meas hB) (hf.comp (advance_meas (n*δ))) (fun _ => hk _)
  have hb : (∫ x in S, f (advance (n*δ) x) ∂R) = ∫ x in S, f x ∂R := by
    have hg := setIntegral_map hS hf.aestronglyMeasurable (μ := R) (advance_meas (n*δ)).aemeasurable
    rwa [(hp _).map_eq,advance_invariant hi n,eq_comm] at hg
  simp only [Function.comp_apply,hv,hb,zero_sub,norm_neg] at ha
  linarith [(lt_div_iff₀ hk').mp hε,show 0 ≤ R.real (B ∆ S) from measureReal_nonneg]

end Kawasaki.Energy

