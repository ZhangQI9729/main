import Kawasaki.FreeMoments

/-! Change both cutoff type and cutoff radius at once. The grid N
is merely a quadrature device, and may be chosen after the radii. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

theorem free_comparison (H : Cutoff ρ) (M : ℝ) (hD : 0 < D)
    (hp : 0 < p) (hs : 4 < s*(2*p:ℕ)) (hm : m ≤ 4) (hl : SamplingAt l)
    (b b' : Bool) {i i' : ℕ} (hJ : 0 < J) (hi : J ≤ i) (hi' : J ≤ i')
    (hn : 8*i ≤ N) (hn' : 8*i' ≤ N) :
    (∫ z, ‖power H (-s) D m b i z - power H (-s) D m b' i' z‖^(2*p) ∂Wick.reference M D) ≤
      besovCost s p l * pointCost M m p (massCost (scale D) N) (changeCost (scale D) J) := by
  have h₁ := (mask_pass H b (hJ.trans_le hi)).mono hi
  have h₂ := (mask_pass H b' (hJ.trans_le hi')).mono hi'
  have hu := free_model hD N
  have hh := (hu.compatible h₁ h₂ hJ).besov hu.nonnegative M hp hm H hl hs
  let f (j : ℕ) (r : Bool) :=
    sampledPower (weights N (freeVariance D)) (basis N (mask ρ r j)) M m
  have hc (j : ℕ) (r : Bool) : Continuous (f j r) := sampled_cont _ _ _ _
  have hc' := ((ext_cont H (-s) N).comp ((hc i b).sub (hc i' b'))).norm.pow (2*p)
  have hc'' := ((power_cont H (-s) D m b i).sub (power_cont H (-s) D m b' i')).norm.pow (2*p)
  apply le_trans _ hh
  apply le_of_eq
  rw [Wick.reference,integral_map (OU.assemble_meas M).aemeasurable
    hc''.aestronglyMeasurable,← (free_modes D N).map_eq]
  erw [integral_map (free_modes D N).measurable.aemeasurable hc'.aestronglyMeasurable]
  have ht (i : ℕ) (h : 8*i ≤ N) : 2*m*i ≤ N :=
    (Nat.mul_le_mul_right i (by omega : 2*m ≤ 8)).trans h
  apply integral_congr_ae
  filter_upwards with x
  simp only [Function.comp_apply,f,exact_power H M (-s) hD b (hJ.trans_le hi) (N := N) (by omega)
    (ht i hn),exact_power H M (-s) hD b' (hJ.trans_le hi') (N := N) (by omega) (ht i' hn'),
    extendField_sub]

end Chaos
end Kawasaki
