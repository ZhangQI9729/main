import Kawasaki.WindowJoint
import Kawasaki.CriticalJoint

/-! Global Brownian coordinates for Definition def:martingale in its given filtration. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.MartingaleSolution
open Comparison ProbeMartingales
open RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ D T M a d : ℝ}
    {W W' : Type} [m : MeasurableSpace W] [m' : MeasurableSpace W']
    {P : Measure W} {R : Measure W'} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {𝓕 : Filtration ℝ m} {𝓖 : Filtration ℝ m'} {Y : FieldVersions H W} {Y' : FieldVersions H W'}
    {G L : W × ℝ → Rough H} {G' L' : W' × ℝ → Rough H}
variable (h : MartingaleSolution P 𝓕 Y M a d ν A χ G L)
    (g : MartingaleSolution R 𝓖 Y' M a d ν A χ G' L')
include h

theorem drivers :
    ∃ U V, FieldSolution P Y M a d ν A χ U V ∧
      ProbeMartingales P 𝓕 a d (fieldMP Y V ν A χ) ∧
      ProbeMartingales P Y.history a d (fieldMP Y V ν A χ) ∧
      ∀ᵐ w ∂P, ∀ p t, 0 ≤ t →
        processMP Y L ν A χ p t w = fieldMP Y V ν A χ p t w := by
  obtain ⟨U,V,hy,he⟩ := h.toField
  have hl := FieldVersions.history_sub h.adapted
  have hm (p : Probe) (t) (hu : 0 ≤ t) :=
    fieldMP_adapted Y (fun hc => (hy.wick hc).2.1) ν A p hu
  have hb : ProbeMartingales P 𝓕 a d (fieldMP Y V ν A χ) := by
    refine ⟨fun T ht p q => ?_⟩
    obtain ⟨N,hN,hn⟩ := h.identities T ht
    have hm' (p : Probe) (t) (hu : t ∈ Icc 0 T) :=
      (hm p t hu.1).mono (hl t hu.1) le_rfl
    have he' (p : Probe) :
        ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, N p t w = fieldMP Y V ν A χ p t w := by
      filter_upwards [hN p,he T ht] with w hw hew t hu
      exact (hw _ hu).trans (hew _ _ hu)
    have hz := fieldMP_zero Y V ν A χ
    exact (hn p q).transfer ht (hz _) (hm' p) (he' p) (hz _) (hm' q) (he' q)
  refine ⟨U,V,hy,hb,⟨fun T ht p q => (hb.bracket T ht p q).smaller hl ht
    (fun t hu => hm p t hu.1) (fun t hu => hm q t hu.1)⟩,?_⟩
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => he n (Nat.cast_nonneg n))] with w hw p t ht
  exact hw ⌈t⌉₊ p t ⟨ht,Nat.le_ceil t⟩

theorem brownian (ha : 0 < a) (hd : 0 < d) :
    ∃ B, BrownianFamily P 𝓕 B ∧
      ∀ᵐ w ∂P, ∀ i t, 0 ≤ t →
        OU.amplitude a d i * B i t w = processMP Y L ν A χ (probe i) t w := by
  obtain ⟨_,V,_,hb,_,he⟩ := h.drivers
  refine ⟨_,(hb.fourier ha hd).standard,?_⟩
  filter_upwards [he] with w hw i t ht
  rw [hw _ _ ht]
  exact mul_inv_cancel_left₀ (OU.amplitude_pos ha hd i).ne' _

end Kawasaki.MartingaleSolution

