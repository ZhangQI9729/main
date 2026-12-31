import Kawasaki.ReversalSpectrum

/-! A polynomial growth constant for the score. It is controlled by two negative Besov norms. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M s K : ℝ} {z : Spectrum}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

def scoreSize (V : WickMap H) (a d ν A χ : ℝ) (x : Little H (-1)) :=
  ((|wickScale a d ν| * (4*π^2) + |wickScale a d A|) * (4 * ‖x‖) +
    |wickScale a d χ| * (4 * ‖V x‖))

theorem score_growth (V : WickMap H) (a d ν A χ : ℝ) (x : Little H (-1)) (k : Frequency) :
    ‖scoreSpectrum V a d ν A χ x k‖ ≤ scoreSize V a d ν A χ x * (1+freqLen k)^3 := by
  have hk := freqLen_nonneg k
  have ho : |omega k| ≤ 4*π^2 * (1+freqLen k)^2 := by
    rw [omega_len,abs_of_nonneg (by positivity)]
    gcongr
    linarith
  have hw : 1 ≤ (1+freqLen k)^2 := one_le_pow₀ (le_add_of_nonneg_right hk)
  have ht : |wickScale a d ν * omega k - wickScale a d A| ≤
      (|wickScale a d ν| * (4*π^2) + |wickScale a d A|) * (1+freqLen k)^2 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left ho (abs_nonneg _))
      (le_mul_of_one_le_right (abs_nonneg _) hw)
  have hu := first_growth zero_le_one le_rfl x k
  have hv := first_growth (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) (V x) k
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have hi := mul_le_mul ht hu (norm_nonneg _) (by positivity)
  have hj := mul_le_mul (le_mul_of_one_le_right (abs_nonneg (wickScale a d χ)) hw)
    hv (norm_nonneg _) (by positivity)
  exact (add_le_add hi hj).trans_eq (by unfold scoreSize; ring)

def scoreDistribution (V : WickMap H) (a d ν A χ : ℝ) (x : Little H (-1)) : TorusDist := by
  refine ⟨scoreSpectrum V a d ν A χ x,?_⟩
  obtain ⟨n,hn⟩ := exists_nat_ge (max (scoreSize V a d ν A χ x) 3)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  refine ⟨n,fun k => (score_growth V a d ν A χ x k).trans ?_⟩
  apply mul_le_mul h₁ _ (by have := freqLen_nonneg k; positivity) (by positivity)
  have hk := le_add_of_nonneg_right (a := (1:ℝ)) (freqLen_nonneg k)
  exact pow_le_pow_right₀ hk (by exact_mod_cast h₂)

end Kawasaki.Reversal

