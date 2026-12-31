import Kawasaki.HighChaosBesov
import Kawasaki.RadiusCauchy

/-! Sharp and smooth free fields on the continuum torus. The sampling grid is exact at the chosen radii. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p r j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}
theorem high_comparison (H : Cutoff ρ) (M : ℝ) (hD : 0 < D)
    (hp : 0 < p) (hr : r ≤ p) (hs : 2*r+2 < s*(2*p:ℕ)) (hm : m ≤ 4) (hl : SamplingAt l)
    (b b' : Bool) (hJ : 0 < J) (hi : (J:ℝ) ≤ R) (hi' : (J:ℝ) ≤ L)
    (hn : 4*⌈2*R⌉₊ ≤ N) (hn' : 4*⌈2*L⌉₊ ≤ N) :
    (∫ z, ‖powerAt H (-s) D m b R z - powerAt H (-s) D m b' L z‖^(2*p) ∂Wick.reference M D) ≤
      besovGain s p r l * pointGain M m p r (massCost (scale D) N) (changeCost (scale D) J) := by
  have h₁ := radius_pass H b hJ hi
  have h₂ := radius_pass H b' hJ hi'
  have hu := free_model hD N
  have hh := (hu.compatible h₁ h₂ hJ).high_besov hu.nonnegative M hp hr hm H hl hs
  let f (y : ℝ) (r : Bool) :=
    sampledPower (weights N (freeVariance D)) (basis N (radiusMask ρ r y)) M m
  have hc (y : ℝ) (r : Bool) : Continuous (f y r) := sampled_cont _ _ _ _
  have hc' := ((ext_cont H (-s) N).comp ((hc R b).sub (hc L b'))).norm.pow (2*p)
  have hc'' := ((powerAt_cont H (-s) D m b R).sub (powerAt_cont H (-s) D m b' L)).norm.pow (2*p)
  apply le_trans _ hh
  apply le_of_eq
  rw [Wick.reference,integral_map (OU.assemble_meas M).aemeasurable
    hc''.aestronglyMeasurable,← (free_modes D N).map_eq]
  erw [integral_map (free_modes D N).measurable.aemeasurable hc'.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Function.comp_apply,f,exact_powerAt H M (-s) hD b hJ hi (N := N) (by omega)
    ((Nat.mul_le_mul_right _ hm).trans hn),exact_powerAt H M (-s) hD b' hJ hi' (N := N)
      (by omega) ((Nat.mul_le_mul_right _ hm).trans hn'),extendField_sub]

theorem high_cost (hv : 0 < V) (M : ℝ) (m p r n : ℕ) :
    pointGain M m p r (massCost V (sizeAt (n+1))) (changeCost V (2^n)) ≤
      pointGain M m p r (2*ceilingCost V) V * ((n:ℝ)+1)^(2*(2*p)) * (((4:ℝ)⁻¹)^n)^r := by
  have hl := zero_le_one.trans (mass_ge hv (sizeAt (n+1)))
  have hC := ceiling_pos hv
  have ht : 0 ≤ translationCost m M := sq_nonneg _
  apply le_trans (b := pointGain M m p r (2*ceilingCost V*((n:ℝ)+1)) (V*((4:ℝ)⁻¹)^n))
  · rw [change_dyadic]
    unfold pointGain loss
    gcongr
    refine (mass_dyadic hv _).trans ?_
    push_cast
    nlinarith [mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) n)]
  apply le_of_eq
  unfold pointGain loss
  rw [show 2*(2*p) = 4*p by omega,pow_mul]
  simp only [mul_pow]
  ring

end Chaos

end Kawasaki

