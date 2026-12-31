import Kawasaki.Nonequilibrium

/-! §8 passage from subsequences to convergence. The analytic
uniqueness assertion of p:unique(ii) and the static identification
assertion of §7 are explicit hypotheses in the results that need them. -/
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

def UniqueFieldLaw (H : Cutoff ρ) (M a d ν A χ : ℝ) :=
  ∀ {W W' : Type} [MeasurableSpace W] [MeasurableSpace W'] {P : Measure W} {R : Measure W'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] {Y : FieldVersions H W}
    {Y' : FieldVersions H W'} {U V U' V' : WickMap H},
    FieldSolution P Y M a d ν A χ U V → FieldSolution R Y' M a d ν A χ U' V' →
    P.map Y.initial = R.map Y'.initial → ∀ T : ℝ, 0 ≤ T →
    P.map (Y.path zero_lt_one T) = R.map (Y'.path zero_lt_one T)

def StationaryMarginal (H : Cutoff ρ) (M a d ν A χ : ℝ) (Φ : ProbabilityMeasure Spectrum) :=
  ∀ {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : FieldVersions H W} {U V : WickMap H},
    StationarySolution P Y M a d ν A χ U V → P.map Y.initial = Φ

namespace Equilibrium
variable {M : ℝ} {π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))}
    {π₀ : ProbabilityMeasure Spectrum} {U V : WickMap H}
    (h : FieldEstimates hx H d M ν A χ) (he : BoundedEntropy η μ)
    (hπ : ∀ n, InitialChange (μ n) (η n) (X n 0) (π n))
    (hi : InitialFourier π K d b π₀)
variable {Φ : ProbabilityMeasure Spectrum} (hu : UniqueFieldLaw H M a d ν A χ)
    (hg : StationaryMarginal H M a d ν A χ Φ)

include h hu
include he hπ hi in
theorem tilted_paths (hp : FieldSolution P Y M a d ν A χ U V) (h0 : P.map Y.initial = π₀) :
    ObservedLimit hx η d id P Y := by
  intro s hs T hT
  refine WeakLimit.of_further (fun n => (h.tight s T hs hT).meas n) (Y.path_meas hs hT)
    (fun ψ hψ => ?_)
  obtain ⟨u,_,_,R,_,_,_,Z,_,hl⟩ := further_limit hx he h.tight hψ
  obtain ⟨_,_,_,hr⟩ := hl.solves h he hπ
  have he' := (hl.initial he hπ hi).1.trans h0.symm
  have eq := FieldVersions.same_path zero_lt_one hs hT (hu hr hp he' T hT)
  exact ⟨u,(hl.tilted s hs T hT).law (Y.path_meas hs hT) eq⟩

include hg in
theorem stationary_paths (hq : StationarySolution Q Y M a d ν A χ U V) :
    CommonLimit hx d id Q Y := by
  intro s hs T hT
  refine WeakLimit.of_further (fun n => (h.tight s T hs hT).meas n) (Y.path_meas hs hT)
    (fun ψ hψ => ?_)
  have hb : BoundedEntropy μ μ := ⟨0,by simp,fun n => by simp⟩
  obtain ⟨u,_,_,_,R,_,_,Z,_,hl⟩ := further_limit hx hb h.tight hψ
  obtain ⟨_,_,hr⟩ := h.stationary hl.reference hl.sub.tendsto_atTop
  have he' := (hg hr).trans (hg hq).symm
  have eq := FieldVersions.same_path zero_lt_one hs hT
    (hu hr.toFieldSolution hq.toFieldSolution he' T hT)
  exact ⟨u,(hl.reference s hs T hT).law (Y.path_meas hs hT) eq⟩

include hg he hπ hi in
theorem global_paths :
    ∃ (W : Type) (_ : MeasurableSpace W) (P Q : Measure W)
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q) (Y : FieldVersions H W)
      (U V : WickMap H),
      StationarySolution Q Y M a d ν A χ U V ∧ FieldSolution P Y M a d ν A χ U V ∧
      P.map Y.initial = π₀ ∧ Q.map Y.initial = Φ ∧ (∀ᵐ x ∂π₀.toMeasure, x ∈ allNegative H) ∧
      klDiv π₀.toMeasure Φ.toMeasure ≠ ∞ ∧
      ObservedLimit hx η d id P Y ∧ CommonLimit hx d id Q Y ∧ P ≪ Q := by
  obtain ⟨_,W,mW,P,Q,hP,hQ,Y,hl⟩ := two_laws hx he h.tight
  obtain ⟨U,V,hq,hp⟩ := hl.solves h he hπ
  obtain ⟨h0,hreg,_,hfin⟩ := hl.initial he hπ hi
  rw [hg hq] at hfin
  exact ⟨W,mW,P,Q,hP,hQ,Y,U,V,hq,hp,h0,hg hq,hreg,hfin,
    tilted_paths h he hπ hi hu hp h0,stationary_paths h hu hg hq,hl.ac⟩

end Equilibrium
end Kawasaki
