import Kawasaki.GlobalExistence
import Kawasaki.EquilibriumConclusion

/-! p:unique(iii) for initial laws on the weak dual of smooth tests, without an entropy restriction. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
open TorusDist
variable {ρ : Plane → ℝ} {a d ν A χ M : ℝ}

theorem global_problem (H : Cutoff ρ) (M A : ℝ) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν)
    (hr : χ = d^2/(6*a) ∨ (χ = 0 ∧ A < 4*Real.pi^2*ν)) :
    ∃ (Φ : ProbabilityMeasure Spectrum) (W : Type) (_ : MeasurableSpace W)
        (Q : Measure W) (_ : IsProbabilityMeasure Q) (Y : FieldVersions H W) (U V : WickMap H),
      Wick.Canonical M a d ν A χ Φ ∧ StationarySolution Q Y M a d ν A χ U V ∧
      Q.map (Y.asDual 0) = (asClassical (recover Φ)).toMeasure ∧
      ∀ π : ProbabilityMeasure ClassicalDual, π.toMeasure ≪ (asClassical (recover Φ)).toMeasure →
        ∃ P : Measure W, IsProbabilityMeasure P ∧ P ≪ Q ∧ P.map (Y.asDual 0) = π.toMeasure ∧
          UniqueProblem H P Y.history Y.asDual M a d ν A χ ∧
          (0 < χ → Wick.CutoffLimits P Y M (wickScale a d ν) U V) := by
  have hc : 0 ≤ χ := by
    rcases hr with rfl|⟨rfl,_⟩
    · positivity
    exact le_rfl
  obtain ⟨_,_,Φ,W,m,Q,hQ,Y,U,V,hΦ,hi,hs,hac⟩ := global_existence H M A ha hd hν hr
  have hrΦ := law_recover_of_initial hi
  have hq : Q.map Y.initial = (law (recover Φ)).toMeasure := by rw [hrΦ,hi]
  refine ⟨Φ,W,m,Q,hQ,Y,U,V,hΦ,hs,FieldVersions.dual_initial
    (FieldVersions.initial_distribution hq),?_⟩
  intro π hπ
  have h₁ : (asFourier π).toMeasure ≪ (asFourier (asClassical (recover Φ))).toMeasure :=
    hπ.map classical.symm.continuous.measurable
  rw [fourier_inverse] at h₁
  have h₂ : (law (asFourier π)).toMeasure ≪ (law (recover Φ)).toMeasure :=
    h₁.map modes_cont.measurable
  rw [hrΦ] at h₂
  obtain ⟨P,hP,hc',hp⟩ := hac _ h₂
  refine ⟨P,hP,hc'.ac,?_,hp.martingaleSolution.classical_unique ha hd hν hc,
    fun hpos => Wick.stationary_transfer hs ha hd hν hpos hc'.ac⟩
  rw [FieldVersions.dual_initial (FieldVersions.initial_distribution hc'.init),classical_inverse]

end Kawasaki

