import Kawasaki.DistributionSolution

/-! Brownian coordinates on the original filtration of an arbitrary distribution-valued solution. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}

def DistributionNoise (P : Measure W) (D : ℝ → W → ClassicalDual) (L : W × ℝ → Rough H)
    (a d ν A χ : ℝ) (B : RealMode → ℝ → W → ℝ) : Prop :=
  ∀ᵐ w ∂P, ∀ i t, 0 ≤ t → OU.amplitude a d i * B i t w =
    (probe i).distributionMP ν A χ D L t w

namespace DistributionSolution
variable (h : DistributionSolution P 𝓕 D M a d ν A χ G L)
include h

theorem martingales :
    ∃ N, ProbeMartingales P 𝓕 a d N ∧
      ∀ p : Probe, ∀ᵐ w ∂P, ∀ t, 0 ≤ t → N p t w = p.distributionMP ν A χ D L t w := by
  choose R hr hb using (fun n : ℕ => (h.identities (n:ℝ) (Nat.cast_nonneg n)).brackets)
  let N (p : Probe) (t : ℝ) := R ⌈t⌉₊ p t
  have hz (p : Probe) : N p 0 = 0 := (hb _ p p).left.zero
  have hm (p : Probe) (t : ℝ) (ht : 0 ≤ t) : Measurable[𝓕 t] (N p t) :=
    (hb ⌈t⌉₊ p p).left.mart.adapted ⟨ht,Nat.le_ceil t⟩ le_rfl
  have he (p : Probe) : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → N p t w = p.distributionMP ν A χ D L t w := by
    filter_upwards [ae_all_iff.mpr (fun n => hr n p)] with w hw t ht
    exact hw ⌈t⌉₊ t ⟨ht,Nat.le_ceil t⟩
  refine ⟨N,⟨?_⟩,he⟩
  intro T hT p q
  obtain ⟨M,he',hM⟩ := (h.identities T hT).brackets
  have hw (p : Probe) : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, M p t w = N p t w := by
    filter_upwards [he p,he' p] with w h₁ h₂ t ht
    exact (h₂ t ht).trans (h₁ t ht.1).symm
  exact (hM p q).transfer hT (hz p) (fun t ht => hm p t ht.1) (hw p)
    (hz q) (fun t ht => hm q t ht.1) (hw q)

theorem brownian (ha : 0 < a) (hd : 0 < d) :
    ∃ B, BrownianFamily P 𝓕 B ∧ DistributionNoise P D L a d ν A χ B := by
  obtain ⟨N,hb,he⟩ := h.martingales
  refine ⟨_,(hb.fourier ha hd).standard,?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => he (probe i))] with w hw i t ht
  rw [← hw i t ht]
  exact mul_inv_cancel_left₀ (OU.amplitude_pos ha hd i).ne' _

end DistributionSolution

end Kawasaki

