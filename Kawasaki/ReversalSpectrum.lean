import Kawasaki.ReversalPair

/-! The distributional logarithmic derivative and the conservative drift, in Fourier variables. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M s K : ℝ} {z : Spectrum}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

def scoreSpectrum (V : WickMap H) (a d ν A χ : ℝ) (x : Little H (-1)) : Spectrum := fun k =>
  ((wickScale a d ν * omega k - wickScale a d A : ℝ) : ℂ) * coeff H (-1) x k +
    (wickScale a d χ : ℂ) * coeff H (-(1/8)) (V x) k

theorem read_score (V : WickMap H) (a d ν A χ : ℝ) (i : RealMode) (x : Little H (-1)) :
    read (scoreSpectrum V a d ν A χ x) i = score V a d ν A χ i x := by
  simp only [RealMode.read,scoreSpectrum,score,correction,coordinates_eq,weight,rate,omega_len,
    freqLen_neg,div_inv_eq_mul,mul_add]
  rw [mul_left_comm (phase _),mul_left_comm (phase _)]
  simp only [Complex.add_re,Complex.re_ofReal_mul]
  ring

theorem score_real {x : Little H (-1)} (hx : RealSpectrum (coeff H (-1) x))
    (hv : RealSpectrum (coeff H (-(1/8)) (V x))) (a d ν A χ : ℝ) :
    RealSpectrum (scoreSpectrum V a d ν A χ x) := by
  intro k
  simp only [scoreSpectrum,omega_len,freqLen_neg,hx k,hv k,map_add,map_mul,Complex.conj_ofReal]

theorem score_drift (V : WickMap H) (ha : 0 < a) (hd : 0 < d)
    (ν A χ : ℝ) (x : Little H (-1)) (k : Frequency) :
    ((1 / (a*d^2) / 2 : ℝ) : ℂ) * lapCoeff (scoreSpectrum V a d ν A χ x) k =
      linearCoeff ν A (coeff H (-1) x) k +
        (χ : ℂ) * lapCoeff (coeff H (-(1/8)) (V x)) k := by
  unfold linearCoeff lapCoeff scoreSpectrum wickScale
  push_cast
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  ring

theorem first_growth (hs : 0 ≤ s) (ht : s ≤ 1) (x : Little H (-s)) (k : Frequency) :
    ‖coeff H (-s) x k‖ ≤ 4 * (1+freqLen k) * ‖x‖ := by
  apply ((little_bound H _ x).growth H hs k).trans
  have hk := freqLen_nonneg k
  have hu : (2:ℝ)^s ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht
  have hv : (1+freqLen k)^s ≤ 1+freqLen k := by
    simpa using Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hk) ht
  calc
    _ ≤ 2*(2*(1+freqLen k)*‖x‖) := by gcongr
    _ = _ := by ring

end Kawasaki.Reversal

