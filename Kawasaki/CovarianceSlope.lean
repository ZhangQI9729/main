import Kawasaki.RowSpectrum

/-! Derivatives of the prescribed spectral covariance and the
unweighted energy along the dissipative row direction. -/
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

def decayEnergy (K : Kac (Grid N)) (Q θ : ℝ) (u : Grid N → ℝ) :=
  ∑ i ∈ freqBox N, K.auxDecay Q θ i * intensity u (index N i)

theorem intensity_zero (hu : ∑ x, u x = 0) : intensity u (index N 0) = 0 := by
  rw [intensity_hat,hat_zero hu]; simp

theorem intensity_deriv (hk : K.TranslationInvariant) (Q θ : ℝ) (u : Grid N → ℝ)
    (i : Frequency) :
    HasDerivAt (fun t => intensity (direction u (relax K Q θ u) t) (index N i))
      (-2*(K.auxDecay Q θ i * intensity u (index N i))) 0 := by
  simp_rw [intensity_step hk]
  convert (((((hasDerivAt_id' (0:ℝ)).mul_const (K.auxDecay Q θ i)).const_sub 1).pow 2).mul_const
    (intensity u (index N i))) using 1
  norm_num
  ring

theorem energy_deriv (hk : K.TranslationInvariant) (Q θ : ℝ) (u : Grid N → ℝ) :
    HasDerivAt (fun t => energy (direction u (relax K Q θ u) t))
      (-2*decayEnergy K Q θ u) 0 := by
  rw [decayEnergy,mul_sum]
  exact HasDerivAt.fun_sum (fun i _ => intensity_deriv hk Q θ u i)

theorem covariance_deriv (hk : K.TranslationInvariant) (h : Stable K Q θ)
    (hu : ∑ x, u x = 0) :
    HasDerivAt (fun t => covariance K Q θ (direction u (relax K Q θ u) t))
      (-2*energy (K.apply u)) 0 := by
  rw [energy,mul_sum]
  unfold covariance
  apply HasDerivAt.fun_sum
  intro i hi
  convert (intensity_deriv hk Q θ u i).mul_const (K.auxVariance Q θ i) using 1
  rw [intensity_apply hk,Kac.auxVariance]
  split
  · subst i
    rw [intensity_zero hu]; ring
  next he =>
    have := (h i hi he).ne'
    field_simp

theorem Stable.decay_pos (h : Stable K Q θ) (hu : ∑ x, u x = 0) (hne : u ≠ 0) :
    0 < decayEnergy K Q θ u := by
  have he := energy_pos hne
  have hn (i : Frequency) (hi : i ∈ freqBox N) :
      0 ≤ K.auxDecay Q θ i * intensity u (index N i) := by
    by_cases h₀ : i = 0
    · subst i; rw [intensity_zero hu,mul_zero]
    exact mul_nonneg (h _ hi h₀).le (intensity_nonneg _ _)
  have hp' : ∃ i ∈ freqBox N, 0 < intensity u (index N i) := by
    by_contra! hv
    exact he.not_ge (sum_nonpos hv)
  obtain ⟨i,hi,hp⟩ := hp'
  have h₀ : i ≠ 0 := fun h₀ => by subst i; rw [intensity_zero hu] at hp; exact lt_irrefl _ hp
  exact sum_pos' hn ⟨i,hi,mul_pos (h _ hi h₀) hp⟩

theorem decay_lower (hc : ∀ i ∈ freqBox N, i ≠ 0 → c ≤ K.auxDecay Q θ i)
    (hu : ∑ x, u x = 0) : c*energy u ≤ decayEnergy K Q θ u := by
  rw [energy,mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases h₀ : i = 0
  · subst i; rw [intensity_zero hu,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (hc _ hi h₀) (intensity_nonneg _ _)

end Kawasaki.Auxiliary
