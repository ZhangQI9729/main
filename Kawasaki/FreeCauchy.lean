import Kawasaki.WindowCosts

/-! Cauchy convergence simultaneously for sharp and smooth cutoffs
in each negative little Besov norm and every finite moment. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

theorem power_window (H : Cutoff ρ) (M : ℝ) (hD : 0 < D)
    (hp : 0 < p) (hs : 4 < s*(2*p:ℕ)) (hm : m ≤ 4) (hl : SamplingAt l) :
    WindowEstimate (Wick.reference M D) (power H (-s) D m) (2*p)
      (besovCost s p l * pointCost M m p (ceilingCost (scale D)) (scale D)) := by
  have hv : 0 < scale D := by unfold scale; positivity
  refine ⟨power_lp _ _ _ _ _,by omega,mul_nonneg (besovCost_pos hs l).le
    (pointCost_nonneg _ _ _ _ hv.le),?_⟩
  intro n b i hi hj
  have ht : 8*i ≤ sizeAt n := by rw [pow_succ] at hj; unfold sizeAt; omega
  have ht' : 8*2^n ≤ sizeAt n := (Nat.mul_le_mul_left _ hi).trans ht
  apply (free_comparison H M hD hp hs hm hl b false (by positivity) hi le_rfl ht ht').trans
  exact (mul_le_mul_of_nonneg_left (window_cost hv M m p n)
    (besovCost_pos hs l).le).trans_eq (by ring)

theorem power_cauchy (H : Cutoff ρ) (M : ℝ) (hD : 0 < D) (hs : 0 < s) (hm : m ≤ 4) :
    JointCauchy (Wick.reference M D) (power H (-s) D m) := by
  intro q hq
  obtain ⟨p,hp₁,hp₂⟩ := (tendsto_natCast_atTop_atTop.eventually
    ((eventually_gt_atTop q).and (eventually_gt_atTop (4/s)))).exists
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have hp : 0 < p := by exact_mod_cast hq'.trans hp₁
  obtain ⟨l,_,hl⟩ := H.sampling
  have ht : 4 < s*(2*p:ℕ) := by
    push_cast
    linarith [(div_lt_iff₀ hs).mp hp₂]
  exact (power_window H M hD hp ht hm hl).cauchy hq' (by push_cast; linarith)

end Chaos
end Kawasaki
