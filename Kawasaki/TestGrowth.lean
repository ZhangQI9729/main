import Kawasaki.JetBounds

/-! Continuity forces at most polynomial growth of the Fourier coefficients. -/
open MeasureTheory Filter Real UnitAddTorus
open scoped Topology ContDiff Real
noncomputable section
namespace Kawasaki.TorusDist
variable {u : Spectrum} {f : C(Torus,ℂ)} {k : Frequency} {m : ℕ}
variable {L : Test → ℂ} (h : IsDistribution L)
include h

theorem IsDistribution.zero : L zeroTest = 0 := by
  have he := h.smul 0 zeroTest
  rwa [show scaleTest 0 zeroTest = zeroTest from Subtype.ext
    (zero_smul ℂ (0 : C(Torus,ℂ))),zero_mul] at he

theorem IsDistribution.growth : ∃ n, (fun k => L (basis (-k))) ∈ modeBox n := by
  by_contra! he
  have hh (n : ℕ) : ∃ k, (n:ℝ)*(1+freqLen k)^n < ‖L (basis (-k))‖ := by
    by_contra! h'
    exact he n h'
  choose k hk using hh
  have ht : Tendsto (fun n => L (scaleTest (shrink n (k n)) (basis (-k n)))) atTop (𝓝 0) := by
    letI : TopologicalSpace Test := smoothTopology
    rw [← h.zero]
    exact (continuous_iff_continuousAt.mp h.continuous zeroTest).tendsto.comp (shrink_zero k)
  have hs := ht.norm
  rw [norm_zero] at hs
  obtain ⟨n,h₁,h₂⟩ := ((eventually_gt_atTop 0).and (hs.eventually (gt_mem_nhds zero_lt_one))).exists
  rw [h.smul,norm_mul,shrink_norm,inv_mul_lt_iff₀ (by
    have := freqLen_nonneg (k n); positivity),mul_one] at h₂
  exact (hk n).not_gt h₂

end Kawasaki.TorusDist

