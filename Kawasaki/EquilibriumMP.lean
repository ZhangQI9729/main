import Kawasaki.WickDrift

/-! Passage from a common subsequential equilibrium limit to the
martingale identities on every window. -/
open MeasureTheory Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem
variable {T s a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β C : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {D ν A χ : ℝ} {φ : ℕ → ℕ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
    {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : FieldVersions H W}

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem LatticeDrift.subseq (hu : LatticeDrift μ X K β ha ρ D d b ν A χ T)
    (hφ : Tendsto φ atTop atTop) :
    LatticeDrift (Ω := fun n => Ω (φ n)) (size := size ∘ φ) (fun n => μ (φ n))
      (fun n => X (φ n)) (fun n => K (φ n)) (β ∘ φ) ha ρ D d b ν A χ T := by
  intro p δ hδ
  have ht : Tendsto (fun i : ℕ × ℕ => (i.1, φ i.2)) (atTop.curry atTop) (atTop.curry atTop) :=
    fun _ he => eventually_curry_iff.mpr ((eventually_curry_iff.mp he).mono
      fun _ h => hφ.eventually h)
  exact (hu p δ hδ).comp ht

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem LatticeBracket.subseq (hu : LatticeBracket μ X K β ha d b T)
    (hφ : Tendsto φ atTop atTop) :
    LatticeBracket (Ω := fun n => Ω (φ n)) (size := size ∘ φ) (fun n => μ (φ n))
      (fun n => X (φ n)) (fun n => K (φ n)) (β ∘ φ) ha d b T :=
  fun p q δ hδ => (hu p q δ hδ).comp hφ

theorem Equilibrium.lattice_drift (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (hn : Tendsto size atTop atTop) (hT : 0 ≤ T)
    (hr : ∀ S z, Tendsto (fun n => (K n).resNorm (β n) (m n) (bonds (axes (size n)))
      (accel a b (mesh (size n)))
      (renormalizedError (K n) (β n) a d b (C n) ν A χ S z)) atTop (𝓝 0))
    (hw : χ = 0 ∨ WickApproximation H size K β m D d b C 3) :
    LatticeDrift μ X K β ha ρ D d b ν A χ T :=
  fun p _ hδ => drift_limit hx hn hT (hr p.support p.z) hw hδ

namespace Equilibrium.CommonLimit
variable (hl : CommonLimit hx d φ P Y)
include hl

theorem chain (hs : 0 < s) (hT : 0 ≤ T) :
    ChainLimit (Ω := fun n => Ω (φ n)) (Y := Y.state hs)
      (fun n => (hx (φ n)).chain)
      (observedField H (-s) (size := size ∘ φ) (fun n => K (φ n)) d b)
      P (fun t => Y.measurable hs (max 0 t))
      (fun w => (Y.state_cont hs w).continuousOn) T := by
  refine ⟨hT,fun _ _ _ => rfl,fun r hr => ?_,?_⟩
  · simp only [FieldVersions.state,max_eq_left hr,max_self]
  · have he : continuousWindow (Y.state hs) (fun w => (Y.state_cont hs w).continuousOn) T =
        Y.path hs T := by
      funext w
      apply DPath.ext
      intro t
      exact congrFun (Y.state_eq hs t.property.1) w
    rw [he]
    exact hl s hs T hT

theorem mp (hφ : Tendsto φ atTop atTop) (hT : 0 ≤ T) (hd : 0 < d) (hb : b < 1)
    (hn : Tendsto size atTop atTop) (hk : ∀ᶠ n in atTop, (K n).TranslationInvariant)
    (hc : LatticeBracket μ X K β ha d b T)
    (hu : LatticeDrift μ X K β ha ρ D d b ν A χ T)
    {Z : ℝ → W → Little H (-(1/8))}
    (hv : RemoveDrift P (Y.state zero_lt_one) Z D ν A χ T) :
    MartingaleIdentities P Y.history (Y.state zero_lt_one) Z a d ν A χ T := by
  exact field_mp (size := size ∘ φ) (K := fun n => K (φ n)) (β := β ∘ φ)
    (hl.chain zero_lt_one hT) hd hb (hn.comp hφ) (hφ.eventually hk)
    (hc.subseq hφ) (hu.subseq hφ) hv

end Equilibrium.CommonLimit
end Kawasaki
