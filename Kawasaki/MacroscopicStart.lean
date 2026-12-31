import Kawasaki.StaticConvergence

/-! §8 c:real. Entropy recovery on the spectrum produces initial
spin laws on exactly the allowed sectors. Equality of entropy then
identifies the limiting process as an initial-density tilt. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
open JumpSystem
variable {T s a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β C : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ η : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (η n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {D ν A χ : ℝ} {φ : ℕ → ℕ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
    {W : Type} [MeasurableSpace W] {P Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Y : FieldVersions H W}
namespace Equilibrium
variable {M : ℝ} {π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))}
    {π₀ : ProbabilityMeasure Spectrum} {U V : WickMap H}
    (h : FieldEstimates hx H d M ν A χ) (he : BoundedEntropy η μ)
    (hπ : ∀ n, InitialChange (μ n) (η n) (X n 0) (π n))
    (hi : InitialFourier π K d b π₀)
variable {Φ : ProbabilityMeasure Spectrum} (hu : UniqueFieldLaw H M a d ν A χ)
    (hg : StationaryMarginal H M a d ν A χ Φ)

include h hg in
theorem realize_start (hfin : klDiv π₀.toMeasure Φ.toMeasure ≠ ∞) :
    ∃ π : ∀ n, ProbabilityMeasure (Config (Grid (size n))),
      (∀ n, ∀ᵐ σ ∂(π n).toMeasure, mag σ = m n) ∧
      InitialBound hx π ∧ InitialFourier π K d b π₀ ∧
      Tendsto (fun n => klDiv (π n).toMeasure (hx n).initialLaw.toMeasure)
        atTop (𝓝 (klDiv π₀.toMeasure Φ.toMeasure)) := by
  letI := TopologicalSpace.metrizableSpaceMetric Spectrum
  obtain ⟨π,hπ,hf,⟨C,hC⟩,hk⟩ := realization
    (S := fun n => Config (Grid (size n))) (fun n => (hx n).initialLaw)
    (fun n => gridSpectrum (K n) d b) (fun _ => measurable_of_countable _)
    (spectrum_convergence h hg) π₀ hfin
  refine ⟨π,fun n => ?_,⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,fun n => ?_⟩,?_,hk⟩
  · exact ((K n).ac_iff_sector (β n) (m n) (hx n).valid (hx n).parity _).mp
      (klDiv_ne_top_iff.mp (hf n)).1
  · exact le_trans (ENNReal.ofReal_toReal (hf n)).symm.le (ENNReal.ofReal_le_ofReal (hC n))
  have hl : WeakLimit (Ω := fun n => Config (Grid (size n))) (fun n => (π n).toMeasure)
      (fun n => gridSpectrum (K n) d b) π₀.toMeasure id := by
    refine ⟨fun _ => measurable_of_countable _,measurable_id,?_⟩
    rw [show probLaw π₀.toMeasure (measurable_id (α := Spectrum)) = π₀ from
      ProbabilityMeasure.toMeasure_injective Measure.map_id]
    exact hπ
  exact fun S => hl.continuous (continuous_pi fun i => continuous_apply (i:Frequency))

include hπ in
theorem TwoLaws.recovery_tilt (hl : TwoLaws hx η d φ P Q Y)
    (h0 : P.map Y.initial = π₀) (hΦ : Q.map Y.initial = Φ)
    (hfin : klDiv π₀.toMeasure Φ.toMeasure ≠ ∞)
    (hk : Tendsto (fun n => klDiv (π n).toMeasure (hx n).initialLaw.toMeasure)
        atTop (𝓝 (klDiv π₀.toMeasure Φ.toMeasure))) :
    P = Q.withDensity (π₀.toMeasure.rnDeriv Φ.toMeasure ∘ Y.initial) := by
  have he : klDiv P Q ≤ klDiv π₀.toMeasure Φ.toMeasure := by
    refine hl.entropy.trans ?_
    refine le_trans (liminf_le_liminf (f := atTop) (Eventually.of_forall fun n => ?_))
      (hk.comp hl.sub.tendsto_atTop).liminf_eq.le
    rw [(hπ _).entropy,(hx _).marginal]
    exact le_rfl
  have he' := he
  rw [← h0,← hΦ] at he'
  have h1 := entropy_equality_tilt ⟨P,inferInstance⟩ ⟨Q,inferInstance⟩
    Y.initial_meas (ne_top_of_le_ne_top hfin he) he'
  simp only [ProbabilityMeasure.coe_mk,h0,hΦ] at h1
  exact h1

end Equilibrium
end Kawasaki
