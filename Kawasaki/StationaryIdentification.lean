import Kawasaki.CriticalIdentification

/-! §7 th:identify. Stationary subsequences suffice for convergence
of the one-time laws on every negative scale. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem
variable {a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {M ν A χ : ℝ} {F : Plane → ℝ} {g R : ℝ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}

namespace Equilibrium


theorem stationary_identification (h : FieldEstimates hx H d M ν A χ) (hd : 0 < d)
    (hν : 0 < ν) (hχ : 0 < χ ∨ (χ = 0 ∧ A < 4*Real.pi^2*ν)) :
    ∃ (Φ : ProbabilityMeasure Spectrum) (W : Type) (_ : MeasurableSpace W)
      (P : Measure W) (_ : IsProbabilityMeasure P) (Y : FieldVersions H W)
      (U V : WickMap H),
      Wick.Canonical M a d ν A χ Φ ∧ StationaryMarginal H M a d ν A χ Φ ∧
      StationarySolution P Y M a d ν A χ U V ∧ P.map Y.initial = Φ ∧
      ∀ s : ℝ, ∀ hs : 0 < s,
        WeakLimit (Ω := fun n => Config (Grid (size n))) (fun n => (hx n).initialLaw.toMeasure)
          (observedField H (-s) K d b) P (Y.field hs 0) := by
  obtain ⟨Φ,⟨hc,hg⟩,_⟩ := Wick.identification H M A ha hd hν hχ
  obtain ⟨φ,W,mW,P,hP,Y,hφ,hl⟩ := common_limit hx h.tight
  obtain ⟨U,V,hs⟩ := h.stationary hl hφ.tendsto_atTop
  refine ⟨Φ,W,mW,P,hP,Y,U,V,hc,hg,hs,hg hs,fun s ht => ?_⟩
  apply static_convergence h hg ht (Y.measurable _ _)
  rw [show coeff H (-s) ∘ Y.field ht 0 = Y.initial from
    funext fun w => Y.consistent ht zero_lt_one w le_rfl]
  exact hg hs

end Equilibrium
end Kawasaki

