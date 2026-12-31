import Kawasaki.FieldFDD
import Kawasaki.MassProcess
import Kawasaki.WickProcess
import Kawasaki.RemoveCutoff

/-! §6 p:stationary-wick. The moment constant is chosen before the
subsequence. The reality and zero-mode constraint hold simultaneously
at all nonnegative times and all regularities. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {s b a d p D : ℝ} {ha : 0 < a}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β C : ℕ → ℝ} {m : ℕ → ℤ}
    {φ : ℕ → ℕ} {r : ℕ}

theorem extendedMoments.subseq {f : ∀ n, Config (Grid (size n)) → Grid (size n) → ℝ}
    (hx : extendedMoments H size K β m f) (hφ : Tendsto φ atTop atTop) :
    extendedMoments H (size ∘ φ) (fun n => K (φ n)) (β ∘ φ) (m ∘ φ) (fun n => f (φ n)) := by
  intro s hs j
  obtain ⟨B,hb,h⟩ := hx s hs j
  exact ⟨B,hb,hφ.eventually h⟩

theorem StaticApproximation.subseq (hw : StaticApproximation H size K β m D d b C r)
    (hφ : Tendsto φ atTop atTop) :
    StaticApproximation H (size ∘ φ) (fun n => K (φ n)) (β ∘ φ) (m ∘ φ) D d b (C ∘ φ) r := by
  intro a ha p hp ε hε
  exact (hw a ha p hp ε hε).mono fun _ he => hφ.eventually he

theorem extendedMoments.uniform_limits
    (hx : extendedMoments H size K β m (fun n => (K n).gridX d b)) (hs : 0 < s) (hp : 0 ≤ p) :
    ∃ B : ℝ, 0 < B ∧ ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (ν : Measure (Little H (-s))), IsFiniteMeasure ν →
        GridLimit H (size ∘ φ) (fun n => K (φ n)) (β ∘ φ) (m ∘ φ) d b (-s) ν →
          Integrable (fun x => ‖x‖^p) ν ∧ (∫ x, ‖x‖^p ∂ν) ≤ B := by
  obtain ⟨B,hb,he⟩ := hx.real_power hs hp
  exact ⟨B,hb,fun φ hφ _ _ hl => WeakArray.moment hl (fun n => (K (φ n)).gibbs_nonneg _ _)
    (continuous_norm.rpow_const fun _ => Or.inr hp)
    (fun _ => Real.rpow_nonneg (norm_nonneg _) p) (hφ.eventually he)⟩

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
    {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : FieldVersions H W}

namespace Equilibrium.CommonLimit
variable (hl : CommonLimit hx d φ P Y) (hφ : Tendsto φ atTop atTop)
include hl hφ

theorem mass {M : ℝ} (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M)) :
    ∀ᵐ w ∂P, ∀ t, 0 ≤ t → ∀ s : ℝ, ∀ hs : 0 < s,
      coeff H (-s) (Y.field hs t w) 0 = (M:ℂ) ∧ RealSpectrum (coeff H (-s) (Y.field hs t w)) := by
  haveI : IsProbabilityMeasure (P.map (Y.field zero_lt_one 0)) :=
    Measure.isProbabilityMeasure_map (Y.measurable _ _).aemeasurable
  have he := (hl.grid zero_lt_one).simultaneous (hl.law zero_lt_one) (Y.continuous zero_lt_one)
    (hm.comp hφ)
  filter_upwards [he] with w hw t ht s hs
  rw [Y.consistent hs zero_lt_one w ht]
  exact hw t ht

theorem moments (hX : extendedMoments H size K β m (fun n => (K n).gridX d b)) (hs : 0 < s) :
    AllLp (P.map (Y.field hs 0)) (fun x => x) :=
  (hl.grid hs).allLp (neg_lt_zero.mpr hs) (hX.subseq hφ)

theorem wick (hn : Tendsto size atTop atTop)
    (hX : extendedMoments H size K β m (fun n => (K n).gridX d b))
    (hw : StaticApproximation H size K β m D d b C r) :
    ∃ U : Little H (-1) → Spectrum, SharedWick (P.map (Y.field zero_lt_one 0)) D r U :=
  (hl.grid zero_lt_one).shared (by norm_num) (hn.comp hφ) (hX.subseq hφ) (hw.subseq hφ)

end Equilibrium.CommonLimit
end Kawasaki
