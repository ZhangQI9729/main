import Kawasaki.CanonicalStart

/-! §8 p:limit-entropy. Further extraction preserves any prescribed
weak limit, and simultaneously gives all stronger path spaces. -/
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

theorem CTight.subseq {E : Type} [MetricSpace E] {Z : ∀ n, Ω n → DPath T E}
    (ht : CTight μ Z) (hφ : Tendsto φ atTop atTop) :
    CTight (Ω := fun n => Ω (φ n)) (fun n => μ (φ n)) (fun n => Z (φ n)) :=
  ⟨fun n => ht.meas (φ n),ht.tight.subseq φ,fun hγ => ht.limits (hφ.comp hγ)⟩

namespace Equilibrium

theorem further_limit (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (he : BoundedEntropy η μ) (ht : ∀ s T : ℝ, 0 < s → 0 ≤ T →
      CTight μ (fun n => (hx n).fieldPath H d s T)) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ (u : ℕ → ℕ) (W : Type) (_ : MeasurableSpace W) (P Q : Measure W)
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q) (Y : FieldVersions H W),
      StrictMono u ∧ TwoLaws hx η d (ψ ∘ u) P Q Y := by
  obtain ⟨u,W,mW,P,Q,hP,hQ,Y,hl⟩ := two_laws (Ω := fun n => Ω (ψ n))
    (size := size ∘ ψ) (K := fun n => K (ψ n)) (fun n => hx (ψ n)) (he.subseq ψ)
      (fun s T hs hT => (ht s T hs hT).subseq hψ.tendsto_atTop)
  exact ⟨u,W,mW,P,Q,hP,hQ,Y,hl.sub,hψ.comp hl.sub,hl.ac,hl.entropy,hl.tilted,hl.reference⟩

theorem TwoLaws.project {ψ u : ℕ → ℕ} (hl : TwoLaws hx η d (ψ ∘ u) P Q Y)
    (hu : Tendsto u atTop atTop) {V : Type} [MeasurableSpace V] {R : Measure V}
    [IsProbabilityMeasure R] {Z : V → DPath T (Little H (-s))}
    (hz : WeakLimit (Ω := fun n => Ω (ψ n)) (fun n => η (ψ n))
      (fun n => (hx (ψ n)).fieldPath H d s T) R Z) (hs : 0 < s) (hT : 0 ≤ T) :
    R.map Z = P.map (Y.path hs T) :=
  (hz.subseq hu).unique (hl.tilted _ hs _ hT)

theorem TwoLaws.window_entropy (hl : TwoLaws hx η d φ P Q Y)
    (hs : 0 < s) (hT : 0 ≤ T) :
    klDiv (P.map (Y.path hs T)) (Q.map (Y.path hs T)) ≤
      liminf (fun n => klDiv (η (φ n)) (μ (φ n))) atTop :=
  (entropy_map_le (P := P) (Q := Q) (Y.path_meas hs hT)).trans hl.entropy

end Equilibrium
end Kawasaki
