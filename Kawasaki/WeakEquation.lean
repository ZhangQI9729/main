import Kawasaki.LocalWeak

/-! The martingale equation and predictable covariation tested against actual smooth polynomials. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}

namespace MartingaleSolution
variable (h : MartingaleSolution P 𝓕 Y M a d ν A χ G L)
include h

theorem weak_eq (ht : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ p : Probe, ∀ t ∈ Icc 0 T,
      p.weakMP ν A χ Y L t w = processMP Y L ν A χ p t w := by
  exact weak_eq_on (c := wickScale a d ν) h.state_real
    (fun hc => ⟨(h.wick hc).2.1,(h.wick hc).2.2 T ht⟩)

theorem weak_equation :
    ∃ N : Probe → ℝ → W → ℝ,
      (∀ᵐ w ∂P, ∀ p : Probe, ∀ t, 0 ≤ t → N p t w = p.weakMP ν A χ Y L t w) ∧
      ∀ T, 0 ≤ T → ∀ p q : Probe,
        LinearBracket P 𝓕 T (N p) (N q) (1/(a*d^2) * ∑ i,
          ∫ v, axisDerivative i (fun x => (p.test.val x).re) v *
            axisDerivative i (fun x => (q.test.val x).re) v ∂haarTorus) := by
  obtain ⟨_,V,_,hb,_,he⟩ := h.drivers
  refine ⟨fieldMP Y V ν A χ,?_,fun T ht p q => ?_⟩
  · filter_upwards [he,ae_all_iff.mpr (fun n : ℕ => h.weak_eq (Nat.cast_nonneg n))]
      with w hw hw' p t ht
    exact (hw' ⌈t⌉₊ p t ⟨ht,Nat.le_ceil t⟩ |>.trans (hw p t ht)).symm
  rw [← Probe.energy_integral]
  exact hb.bracket T ht p q

end MartingaleSolution

end Kawasaki

