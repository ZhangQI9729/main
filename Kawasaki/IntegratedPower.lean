import Kawasaki.GaussianWick
import Kawasaki.GaussianIdentification

/-! The zero Fourier coefficient is both the integrated sharp Wick
power and an exact average of the sampled power. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos RealMode
variable {ρ : Plane → ℝ} {D M s a d ν A χ r q : ℝ} {N m p J l n : ℕ}

def averageRow (N : ℕ) (_ : Grid N) : ℝ := (Fintype.card (Grid N):ℝ)⁻¹

theorem average_symbol (k : Grid N) :
    symbol (averageRow N) k = if k = 0 then 1 else 0 := by
  rw [symbol,averageRow_eq,← Finset.mul_sum,mode_sum]
  split
  · push_cast; exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  · rw [mul_zero]
where averageRow_eq : averageRow N = fun _ => (Fintype.card (Grid N):ℝ)⁻¹ := rfl

theorem average_unit (i : Grid N) : intensity (averageRow N) i ≤ 1 := by
  rw [intensity,average_symbol]; split <;> simp

theorem average_mass (N : ℕ) : ∑ i, intensity (averageRow N) i ≤ 1 := by
  simp [intensity,average_symbol,apply_ite]

theorem extension_average (f : Grid N → ℝ) :
    fourierT (extension (fun x => (f x:ℂ))) 0 = (evaluate (averageRow N) f : ℂ) := by
  rw [extension_coeff,if_pos (mem_freqBox.mpr ⟨Nat.zero_le _,Nat.zero_le _⟩)]
  rw [show index N 0 = 0 by simp [index]]
  simp [dft,rawFT,evaluate,averageRow,← Finset.mul_sum,div_eq_inv_mul]

theorem sharp_coeff (H : Cutoff ρ) (s D : ℝ) (m J : ℕ) (z : Spectrum) (hz : RealSpectrum z) :
    Kawasaki.coeff H s (power H s D m true J z) 0 = (sharpEnergy D m J z : ℂ) := by
  have ht : RealSpectrum (fun k => (mask ρ true J k:ℂ) * z k) := by
    intro k; simp [mask,hz k]
  have he (v : Torus) : (↑(trigSum (disk J) z v).re : ℂ) = trigSum (disk J) z v := by
    rw [← disk_truncation ρ]
    exact ht.real _ _
  rw [power_coeff,wickPoly,disk_truncation,disk_variance,fourierT,sharpEnergy,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with v
  rw [hermiteT_real (he v)]
  simp

theorem reference_real (M D : ℝ) : ∀ᵐ z ∂reference M D, RealSpectrum z := by
  have he : MeasurableSet {z | RealSpectrum z} := by
    simp only [RealSpectrum,Set.setOf_forall]
    exact MeasurableSet.iInter fun k => (isClosed_eq (continuous_apply (-k))
      (Complex.continuous_conj.comp (continuous_apply k))).measurableSet
  exact (ae_map_iff (OU.assemble_meas M).aemeasurable he).mpr (ae_of_all _ (assemble_real M))

theorem sharp_lp (H : Cutoff ρ) (M D : ℝ) (m J : ℕ) :
    AllLp (reference M D) (sharpEnergy D m J) := by
  have hu := power_lp H M (-1) D m true J
  intro p hp
  apply (hu p hp).of_le_mul (sharp_meas _ _ _).aestronglyMeasurable
    (c := coefficientCost (-1) 0)
  filter_upwards [reference_real M D] with z hz
  have he := coeff_norm H (-1) (power H (-1) D m true J z) 0
  rw [sharp_coeff _ _ _ _ _ _ hz,Complex.norm_real] at he
  exact he

end Kawasaki.Wick
