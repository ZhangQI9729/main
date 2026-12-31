import Kawasaki.RadiusProjection

/-! Comparison of arbitrary radii under the reference law. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

variable {b : Bool} {r : ℕ → ℝ}

theorem powerAt_lp {P : Measure Spectrum} [IsProbabilityMeasure P]
    (h : ∀ k, AllLp P (fun x => x k)) (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (b : Bool) (R : ℝ) :
    AllLp P (powerAt H s D m b R) := by
  have hf : AllLp P (cutAt ρ b R) := by
    unfold cutAt project trigSum
    exact AllLp.finset _ fun k _ => ((AllLp.const (radiusMask ρ b R k : ℂ)).mul
      (h k)).smul (AllLp.const (charT k))
  have hg : AllLp P (polynomialAt ρ D m b R) :=
    hf.hermiteT _ _
  have hc (k : Frequency) : AllLp P
      (fun z => fourierT (polynomialAt ρ D m b R z) k) := by
    have hm := (fourierT_cont k).comp
      ((hermiteT_cont m (varianceAt ρ D b R)).comp (project_cont ⌈2*R⌉₊ (radiusMask ρ b R)))
    exact fun p hp => (hg p hp).mono hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => fourierT_le _ _)
  unfold powerAt encode
  exact AllLp.finset _ fun k _ => (hc k).smul (AllLp.const _)


theorem radius_comparison (H : Cutoff ρ) (M : ℝ) (hD : 0 < D)
    (hp : 0 < p) (hs : 4 < s*(2*p:ℕ)) (hm : m ≤ 4) (hl : SamplingAt l)
    (b b' : Bool) (hJ : 0 < J) (hi : (J:ℝ) ≤ R) (hi' : (J:ℝ) ≤ L)
    (hn : 4*⌈2*R⌉₊ ≤ N) (hn' : 4*⌈2*L⌉₊ ≤ N) :
    (∫ z, ‖powerAt H (-s) D m b R z - powerAt H (-s) D m b' L z‖^(2*p) ∂Wick.reference M D) ≤
      besovCost s p l * pointCost M m p (massCost (scale D) N) (changeCost (scale D) J) := by
  have h₁ := radius_pass H b hJ hi
  have h₂ := radius_pass H b' hJ hi'
  have hu := free_model hD N
  have hh := (hu.compatible h₁ h₂ hJ).besov hu.nonnegative M hp hm H hl hs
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

end Chaos

end Kawasaki

