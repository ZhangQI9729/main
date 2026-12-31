import Kawasaki.NoiseRemainder

/-! Fourier accounting for an arbitrary deterministic real row.
Energy is the unnormalised sum of squared row symbols. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}
open scoped ComplexConjugate

def energy (u : Grid N → ℝ) := ∑ i ∈ freqBox N, intensity u (index N i)

def covariance (K : Kac (Grid N)) (Q θ : ℝ) (u : Grid N → ℝ) :=
  ∑ i ∈ freqBox N, intensity u (index N i) * K.auxVariance Q θ i

theorem intensity_hat (u : Grid N → ℝ) (i : Frequency) :
    intensity u (index N i) = (Fintype.card (Grid N):ℝ)^2 * ‖hat u i‖^2 := by
  have hn : (Fintype.card (Grid N):ℝ) ≠ 0 := by positivity
  have hu : rawFT (fun x => (u x:ℂ)) (index N i) = conj (symbol u (index N i)) := by
    simp only [rawFT,symbol,map_sum,map_mul,Complex.conj_ofReal]
  rw [hat,dft,hu,norm_div,Complex.norm_conj,Complex.norm_natCast,Chaos.intensity]
  field_simp

theorem energy_eq (u : Grid N → ℝ) :
    energy u = Fintype.card (Grid N) * ∑ x, u x ^ 2 := by
  have hn : (Fintype.card (Grid N):ℝ) ≠ 0 := by positivity
  simp only [energy,intensity_hat,← mul_sum,← hat_sq]
  field_simp

theorem energy_nonneg (u : Grid N → ℝ) : 0 ≤ energy u := by
  rw [energy_eq]
  positivity

theorem energy_pos (hu : u ≠ 0) : 0 < energy u := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hu
  rw [energy_eq]
  exact mul_pos (by positivity) (sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x,mem_univ _,sq_pos_of_ne_zero hx⟩)

theorem Stable.nonneg (h : Stable K Q θ) (hi : i ∈ freqBox N) :
    0 ≤ K.auxVariance Q θ i := by
  unfold Kac.auxVariance
  split
  · exact le_rfl
  next he => exact div_nonneg (sq_nonneg _) (h i hi he).le

theorem Stable.covariance_nonneg (h : Stable K Q θ) (u : Grid N → ℝ) :
    0 ≤ covariance K Q θ u := sum_nonneg fun _ hi =>
  mul_nonneg (intensity_nonneg _ _) (h.nonneg hi)

theorem energy_loading (K : Kac (Grid N)) (hd : 0 < δ)
    (hQ : Q = Fintype.card (Grid N)*δ^2) (u : Grid N → ℝ) :
    Q * ∑ x, loading K δ u x ^ 2 = energy (K.apply u) := by
  rw [energy_eq,hQ]
  simp only [loading,div_pow,← sum_div]
  field_simp

theorem intensity_apply (hk : K.TranslationInvariant) (u : Grid N → ℝ) (i : Frequency) :
    intensity (K.apply u) (index N i) =
      K.symbol (index N i)^2 * intensity u (index N i) := by
  rw [intensity_hat,intensity_hat,hat_apply hk,norm_mul,Complex.norm_real,norm_eq_abs,
    mul_pow,sq_abs]
  ring

theorem relax_step (K : Kac (Grid N)) (Q θ : ℝ) (u : Grid N → ℝ) (t : ℝ) :
    direction u (relax K Q θ u) t = Refresh.lin K θ (Q*t) u := by
  funext x
  simp only [direction,Pi.add_apply,Pi.smul_apply,smul_eq_mul,relax,Refresh.lin]
  ring

theorem intensity_step (hk : K.TranslationInvariant) (Q θ : ℝ) (u : Grid N → ℝ)
    (t : ℝ) (i : Frequency) :
    intensity (direction u (relax K Q θ u) t) (index N i) =
      (1-t*K.auxDecay Q θ i)^2*intensity u (index N i) := by
  rw [relax_step,intensity_hat,intensity_hat,hat_lin hk,norm_mul,Complex.norm_real,norm_eq_abs,
    mul_pow,sq_abs,factor,Kac.auxDecay]
  ring

end Kawasaki.Auxiliary
