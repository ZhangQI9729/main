import Kawasaki.WindowCongruence
import Kawasaki.FieldSolution

/-! Gluing the martingale versions on integer windows by taking the
version for the first integer horizon containing each time. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}
    {m₀ d ν A χ : ℝ}

structure ProbeMartingales (P : Measure W) (𝓕 : Filtration ℝ m) (a d : ℝ)
    (N : Probe → ℝ → W → ℝ) : Prop where
  bracket : ∀ T, 0 ≤ T → ∀ p q, LinearBracket P 𝓕 T (N p) (N q) (p.energy q a d)

def fieldMP (Y : FieldVersions H W) (V : WickMap H) (ν A χ : ℝ) (p : Probe) :=
  p.mp ν A χ (Y.state zero_lt_one) (fun t w => V (Y.state zero_lt_one t w))

theorem FieldSolution.martingales (h : FieldSolution P Y m₀ a d ν A χ U V) :
    ∃ N, ProbeMartingales P Y.history a d N ∧
      ∀ p, ∀ᵐ w ∂P, ∀ t, 0 ≤ t → N p t w = fieldMP Y V ν A χ p t w := by
  choose R hr hb using (fun n : ℕ => h.identities (n:ℝ) (Nat.cast_nonneg n))
  let N (p : Probe) (t : ℝ) := R ⌈t⌉₊ p t
  have hz (p : Probe) : N p 0 = 0 := (hb _ p p).left.zero
  have hm (p : Probe) (t : ℝ) (ht : 0 ≤ t) : Measurable[Y.history t] (N p t) :=
    (hb ⌈t⌉₊ p p).left.mart.adapted ⟨ht,Nat.le_ceil t⟩ le_rfl
  have he (p : Probe) : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → N p t w = fieldMP Y V ν A χ p t w := by
    filter_upwards [ae_all_iff.mpr (fun n => hr n p)] with w hw t ht
    exact hw ⌈t⌉₊ t ⟨ht,Nat.le_ceil t⟩
  refine ⟨N,⟨?_⟩,he⟩
  intro T hT p q
  obtain ⟨M,he',hM⟩ := h.identities T hT
  have hw (p : Probe) : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, M p t w = N p t w := by
    filter_upwards [he p,he' p] with w h₁ h₂ t ht
    exact (h₂ t ht).trans (h₁ t ht.1).symm
  exact (hM p q).transfer hT (hz p) (fun t ht => hm p t ht.1) (hw p)
    (hz q) (fun t ht => hm q t ht.1) (hw q)

end Kawasaki
