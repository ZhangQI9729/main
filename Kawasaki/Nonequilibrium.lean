import Kawasaki.FieldEstimates

/-! §8 th:nonequilibrium-limits and p:limit-entropy with the
static moment and approximation inputs displayed in FieldEstimates. -/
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

include h he hπ

theorem TwoLaws.solves (hl : TwoLaws hx η d φ P Q Y) :
    ∃ U V, StationarySolution Q Y M a d ν A χ U V ∧ FieldSolution P Y M a d ν A χ U V := by
  obtain ⟨U,V,hq⟩ := h.stationary hl.reference hl.sub.tendsto_atTop
  exact ⟨U,V,hq,hl.solution hπ he hq h.hd h.hb h.hn h.hk h.bracket h.drift⟩

include hi in
theorem nonequilibrium_limit {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {R : Measure W} [IsProbabilityMeasure R] {Z : W → DPath T (Little H (-s))}
    (hz : WeakLimit (Ω := fun n => Ω (ψ n)) (fun n => η (ψ n))
      (fun n => (hx (ψ n)).fieldPath H d s T) R Z) (hs : 0 < s) (hT : 0 ≤ T) :
    ∃ (u : ℕ → ℕ) (W' : Type) (_ : MeasurableSpace W') (P Q : Measure W')
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q) (Y : FieldVersions H W')
      (U V : WickMap H),
      StrictMono u ∧ TwoLaws hx η d (ψ ∘ u) P Q Y ∧ R.map Z = P.map (Y.path hs T) ∧
      StationarySolution Q Y M a d ν A χ U V ∧ FieldSolution P Y M a d ν A χ U V ∧
      P.map Y.initial = π₀ ∧ (∀ᵐ x ∂π₀.toMeasure, x ∈ allNegative H) ∧
      klDiv π₀.toMeasure (Q.map Y.initial) ≠ ∞ ∧
      klDiv (P.map (Y.path hs T)) (Q.map (Y.path hs T)) ≤
        liminf (fun n => klDiv (π (ψ (u n))).toMeasure (hx (ψ (u n))).initialLaw.toMeasure) atTop := by
  obtain ⟨u,W',mW',P,Q,hP,hQ,Y,hu,hl⟩ := further_limit hx he h.tight hψ
  obtain ⟨U,V,hq,hp⟩ := hl.solves h he hπ
  obtain ⟨h0,hreg,_,hfin⟩ := hl.initial he hπ hi
  refine ⟨u,W',mW',P,Q,hP,hQ,Y,U,V,hu,hl,hl.project hu.tendsto_atTop hz hs hT,
    hq,hp,h0,hreg,hfin,?_⟩
  refine (hl.window_entropy hs hT).trans (liminf_le_liminf (Eventually.of_forall fun n => ?_))
  rw [(hπ _).entropy,(hx _).marginal]
  exact le_rfl

end Equilibrium
end Kawasaki
