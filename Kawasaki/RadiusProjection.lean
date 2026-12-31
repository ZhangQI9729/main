import Kawasaki.RadiusMask

/-! Bandlimited encoding and exact quadrature for arbitrary radii. -/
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

theorem varianceAt_box (H : Cutoff ρ) (D : ℝ) (b : Bool) (hR : 0 < R) (hn : ⌈2*R⌉₊ ≤ N) :
    varianceAt ρ D b R = ∑ k ∈ freqBox N, radiusMask ρ b R k^2 * freeVariance D k := by
  apply sum_subset (freqBox_mono hn)
  exact fun k _ hk => by simp [radius_support H b hR k hk]

theorem powerAt_support (ρ : Plane → ℝ) (D : ℝ) (m : ℕ) (b : Bool) (R : ℝ) (z : Spectrum) :
    covers (freqBox (m*⌈2*R⌉₊)) (fourierT (polynomialAt ρ D m b R z)) :=
  (project_support _ _ _).hermite m _

theorem powerAt_coeff (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (b : Bool) (R : ℝ) (z : Spectrum) :
    Kawasaki.coeff H s (powerAt H s D m b R z) = fourierT (polynomialAt ρ D m b R z) :=
  coeff_finite H _ (powerAt_support _ _ _ _ _ _)

theorem powerAt_cont (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (b : Bool) (R : ℝ) :
    Continuous (powerAt H s D m b R) :=
  (encode_cont H s _).comp (continuous_pi fun k => (fourierT_cont k).comp
    ((hermiteT_cont m _).comp (project_cont _ _)))

theorem exact_powerAt (H : Cutoff ρ) (M s : ℝ) (hD : 0 < D) (b : Bool)
    (hJ : 0 < J) (hr : (J:ℝ) ≤ R) (hn : ⌈2*R⌉₊ ≤ N) (hm : m*⌈2*R⌉₊ ≤ N) (x : RealMode → ℝ) :
    powerAt H s D m b R (assemble M x) = extendField H s
      (sampledPower (weights N (freeVariance D)) (basis N (radiusMask ρ b R)) M m
        ((box N).restrict x)) := by
  have hp := radius_pass H b hJ hr
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hu := free_model hD N
  apply coeff_injective H s
  rw [powerAt_coeff,extendField_fourier]
  congr 1
  conv_lhs => rw [← grid_exact_reconstruct hm (powerAt_support _ _ _ _ _ _)]
  congr 1
  funext y
  rw [polynomialAt,sampledPower,basis_variance hp.even hu.even hu.zero,varianceAt_box H D b hR hn]
  symm
  apply hermiteT_real
  rw [cutAt,← project_mono hn (radius_support H b hR),project_grid hp.even hp.zero]

end Chaos

end Kawasaki

