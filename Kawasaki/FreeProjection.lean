import Kawasaki.WickTruncation

/-! Exact sampling of both Hermite fields on any sufficiently fine grid.
Comparison takes place in the original common free law. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

def scale (D : ℝ) := (D*(4*π^2))⁻¹

theorem free_eq (D : ℝ) (k : Frequency) :
    freeVariance D k = scale D * (freqLen k^2)⁻¹ := by
  by_cases h : k = 0
  · simp [freeVariance,h]
  rw [freeVariance,if_neg h,omega_len,← mul_assoc,mul_inv,scale]

theorem free_model (hD : 0 < D) (N : ℕ) : Covariance (freeVariance D) N (scale D) := by
  have hs : 0 < scale D := by unfold scale; positivity
  exact ⟨hs,fun k => by simp only [free_eq,freqLen_neg],by simp [freeVariance],
    fun k _ => by rw [free_eq]; positivity,fun k _ => (free_eq _ _).le⟩

theorem free_modes (D : ℝ) (N : ℕ) :
    MeasurePreserving (box N).restrict (Quadratic.product (weight D))
      (normalProduct (weights N (freeVariance D))) := by
  constructor
  · exact (box N).measurable_restrict
  rw [Quadratic.product,Measure.infinitePi_map_restrict,normalProduct]
  have he : weights N (freeVariance D) = fun i => weight D i.val := by
    funext i
    rw [weights,freeVariance,if_neg (HalfWave.nonzero _)]
    rfl
  rw [he]
  rfl

theorem variance_box (H : Cutoff ρ) (D : ℝ) (sharp : Bool) (hJ : 0 < J) (hn : 2*J ≤ N) :
    variance ρ D sharp J =
      ∑ k ∈ freqBox N, mask ρ sharp J k^2 * freeVariance D k := by
  apply sum_subset (freqBox_mono hn)
  exact fun k _ hk => by simp [mask_support H sharp hJ k hk]

theorem power_support (ρ : Plane → ℝ) (D : ℝ) (m : ℕ) (sharp : Bool) (J : ℕ) (z : Spectrum) :
    covers (freqBox (2*m*J)) (fourierT (wickPoly ρ D m sharp J z)) := by
  rw [show 2*m*J = m*(2*J) by ring]
  exact (project_support _ _ _).hermite m _

theorem power_coeff (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (sharp : Bool) (J : ℕ) (z : Spectrum) :
    Kawasaki.coeff H s (power H s D m sharp J z) = fourierT (wickPoly ρ D m sharp J z) :=
  coeff_finite H _ (power_support _ _ _ _ _ _)

theorem power_cont (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (sharp : Bool) (J : ℕ) :
    Continuous (power H s D m sharp J) :=
  (encode_cont H s _).comp (continuous_pi fun k => (fourierT_cont k).comp
    ((hermiteT_cont m _).comp (project_cont _ _)))

theorem exact_power (H : Cutoff ρ) (M s : ℝ) (hD : 0 < D) (sharp : Bool) (hJ : 0 < J)
    (hn : 2*J ≤ N) (hm : 2*m*J ≤ N) (x : RealMode → ℝ) :
    power H s D m sharp J (assemble M x) = extendField H s
      (sampledPower (weights N (freeVariance D)) (basis N (mask ρ sharp J)) M m
        ((box N).restrict x)) := by
  have hp := mask_pass H sharp hJ
  have hu := free_model hD N
  apply coeff_injective H s
  rw [power_coeff,extendField_fourier]
  congr 1
  conv_lhs => rw [← grid_exact_reconstruct hm (power_support _ _ _ _ _ _)]
  congr 1
  funext y
  rw [wickPoly,sampledPower,basis_variance hp.even hu.even hu.zero,variance_box H D sharp hJ hn]
  symm
  apply hermiteT_real
  rw [truncation,← project_mono hn (mask_support H sharp hJ),project_grid hp.even hp.zero]

end Chaos
end Kawasaki
