import Kawasaki.MacroscopicStart

/-! §8 conditional assembly of thm:main(i)–(iii). This file does
not assume path convergence. Its three mathematical inputs are the
lattice estimates, the uniqueness in law of solutions, and identification
of the one-time stationary marginal. -/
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

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem ObservedLimit.sobolev (hl : ObservedLimit hx η d id P Y) (hs : 0 < s) (hT : 0 ≤ T) :
    WeakLimit η (fun n w => sobolevPath H hs ((hx n).fieldPath H d (s/2) T w))
      P (sobolevPath H hs ∘ Y.path (half_pos hs) T) :=
  sobolev_limit H hs (hl _ (half_pos hs) _ hT)

theorem ObservedLimit.entropy (hp : ObservedLimit hx η d id P Y)
    (hq : CommonLimit hx d id Q Y)
    (hk : ∀ n, klDiv (η n) (μ n) = klDiv (π n).toMeasure (hx n).initialLaw.toMeasure)
    (hs : 0 < s) (hT : 0 ≤ T) :
    klDiv (P.map (Y.path hs T)) (Q.map (Y.path hs T)) ≤
      liminf (fun n => klDiv (π n).toMeasure (hx n).initialLaw.toMeasure) atTop := by
  simp only [← hk]
  exact (hp _ hs _ hT).entropy (hq _ hs _ hT)

include h hu hg

theorem equilibrium_paths :
    ∃ (W : Type) (_ : MeasurableSpace W) (Q : Measure W) (_ : IsProbabilityMeasure Q)
      (Y : FieldVersions H W) (U V : WickMap H),
      StationarySolution Q Y M a d ν A χ U V ∧ Q.map Y.initial = Φ ∧ CommonLimit hx d id Q Y ∧
      ∀ s : ℝ, ∀ hs : 0 < s,
        WeakLimit (Ω := fun n => Config (Grid (size n))) (fun n => (hx n).initialLaw.toMeasure)
          (observedField H (-s) K d b) Q (Y.field hs 0) ∧
        ∀ T, 0 ≤ T → WeakLimit μ (fun n w => sobolevPath H hs ((hx n).fieldPath H d (s/2) T w))
          Q (sobolevPath H hs ∘ Y.path (half_pos hs) T) := by
  obtain ⟨φ,W,mW,Q,hQ,Y,hφ,hl⟩ := common_limit hx h.tight
  obtain ⟨U,V,hs⟩ := h.stationary hl hφ.tendsto_atTop
  have hq := stationary_paths h hu hg hs
  exact ⟨W,mW,Q,hQ,Y,U,V,hs,hg hs,hq,fun _ ht =>
    ⟨hq.static ht,fun _ hT => ObservedLimit.sobolev (η := μ) (hx := hx) hq ht hT⟩⟩

include hi in
theorem initial_paths (hb : InitialBound hx π) :
    ∃ (η : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (η n))
      (W : Type) (_ : MeasurableSpace W) (P Q : Measure W)
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q) (Y : FieldVersions H W)
      (U V : WickMap H),
      (∀ n, InitialChange (μ n) (η n) (X n 0) (π n)) ∧
      StationarySolution Q Y M a d ν A χ U V ∧ FieldSolution P Y M a d ν A χ U V ∧
      P.map Y.initial = π₀ ∧ Q.map Y.initial = Φ ∧ (∀ᵐ x ∂π₀.toMeasure, x ∈ allNegative H) ∧
      klDiv π₀.toMeasure Φ.toMeasure ≠ ∞ ∧
      ObservedLimit hx η d id P Y ∧ CommonLimit hx d id Q Y ∧ P ≪ Q ∧
      ∀ s : ℝ, ∀ hs : 0 < s, ∀ T, 0 ≤ T →
        WeakLimit η (fun n w => sobolevPath H hs ((hx n).fieldPath H d (s/2) T w))
          P (sobolevPath H hs ∘ Y.path (half_pos hs) T) ∧
        klDiv (P.map (Y.path hs T)) (Q.map (Y.path hs T)) ≤
          liminf (fun n => klDiv (π n).toMeasure (hx n).initialLaw.toMeasure) atTop := by
  obtain ⟨η,hη,hπ,hk,he⟩ := hb.realize
  obtain ⟨W,mW,P,Q,hP,hQ,Y,U,V,hq,hp,h0,hΦ,hreg,hfin,hl,hr,hac⟩ := global_paths h he hπ hi hu hg
  exact ⟨η,hη,W,mW,P,Q,hP,hQ,Y,U,V,hπ,hq,hp,h0,hΦ,hreg,hfin,hl,hr,hac,
    fun _ hs _ hT => ⟨hl.sobolev hs hT,hl.entropy hr hk hs hT⟩⟩

theorem realize_paths (hfin : klDiv π₀.toMeasure Φ.toMeasure ≠ ∞) :
    ∃ (π : ∀ n, ProbabilityMeasure (Config (Grid (size n))))
      (η : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (η n))
      (W : Type) (_ : MeasurableSpace W) (P Q : Measure W)
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q) (Y : FieldVersions H W)
      (U V : WickMap H),
      (∀ n, ∀ᵐ σ ∂(π n).toMeasure, mag σ = m n) ∧
      InitialBound hx π ∧ InitialFourier π K d b π₀ ∧
      Tendsto (fun n => klDiv (π n).toMeasure (hx n).initialLaw.toMeasure)
        atTop (𝓝 (klDiv π₀.toMeasure Φ.toMeasure)) ∧
      (∀ n, InitialChange (μ n) (η n) (X n 0) (π n)) ∧
      StationarySolution Q Y M a d ν A χ U V ∧ FieldSolution P Y M a d ν A χ U V ∧
      P.map Y.initial = π₀ ∧ Q.map Y.initial = Φ ∧
      ObservedLimit hx η d id P Y ∧ CommonLimit hx d id Q Y ∧
      P = Q.withDensity (π₀.toMeasure.rnDeriv Φ.toMeasure ∘ Y.initial) := by
  obtain ⟨π,hsec,hb,hinit,hk⟩ := realize_start h hg hfin
  obtain ⟨η,hη,hπ,_,he⟩ := hb.realize
  obtain ⟨_,W,mW,P,Q,hP,hQ,Y,hl⟩ := two_laws hx he h.tight
  obtain ⟨U,V,hq,hp⟩ := hl.solves h he hπ
  have h0 := (hl.initial he hπ hinit).1
  exact ⟨π,η,hη,W,mW,P,Q,hP,hQ,Y,U,V,hsec,hb,hinit,hk,hπ,hq,hp,h0,hg hq,
    tilted_paths h he hπ hinit hu hp h0,stationary_paths h hu hg hq,
    hl.recovery_tilt hπ h0 (hg hq) hfin hk⟩

end Equilibrium
end Kawasaki
