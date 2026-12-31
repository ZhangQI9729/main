import Kawasaki.InitialBracket
import Kawasaki.StationaryIdentification

/-! §2 p:unique(iii). Existence from any absolutely continuous
initial law by tilting one global stationary solution at time zero. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {W S : Type} [m : MeasurableSpace W] [MeasurableSpace S]
    {P Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ}
    {X : W → S} {π₀ : ProbabilityMeasure S}

variable {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}
    {d ν A χ m₀ D : ℝ} {r : ℕ} {π Φ : ProbabilityMeasure Spectrum}

theorem SolutionWick.ac (hw : SolutionWick Q Y D r U) (ha : P ≪ Q) :
    SolutionWick P Y D r U := by
  haveI : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩
  intro T hT
  exact ⟨ha.ae_le (hw T hT).1,probability_limit_ac ha (hw T hT).2⟩

theorem FieldVersions.initial_adapted (Y : FieldVersions H W) :
    Measurable[Y.history 0] Y.initial := by
  have hh := (Y.adapted zero_lt_one 0).measurable
  rw [Y.state_eq zero_lt_one (le_refl 0)] at hh
  exact (coeff_embedding H _).measurable.comp hh

theorem FieldSolution.initial_change (h : FieldSolution Q Y m₀ a d ν A χ U V)
    (he : InitialChange Q P Y.initial π) : FieldSolution P Y m₀ a d ν A χ U V := by
  refine ⟨h.adapted,he.ac.ae_le h.mass,fun hc => ?_,fun T hT => ?_⟩
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := h.wick hc
    exact ⟨h₁,h₂,h₃.ac he.ac,h₄.ac he.ac⟩
  obtain ⟨N,hN,hb⟩ := h.identities T hT
  exact ⟨N,fun p => he.ac.ae_le (hN p),fun p q =>
    he.bracket Y.initial_adapted hT (hb p p) (hb q q) (hb p q)⟩

omit [IsProbabilityMeasure P] in
theorem FieldSolution.existence_ac (h : FieldSolution Q Y m₀ a d ν A χ U V)
    (hg : Q.map Y.initial = Φ) (ha : π.toMeasure ≪ Φ.toMeasure) :
    ∃ P : Measure W, IsProbabilityMeasure P ∧ InitialChange Q P Y.initial π ∧
      FieldSolution P Y m₀ a d ν A χ U V := by
  obtain ⟨P,hP,he⟩ := Kawasaki.initial_change (μ := Q) (π := π)
    Y.initial_meas (hg.symm ▸ ha)
  exact ⟨P,hP,he,h.initial_change he⟩

end Kawasaki

