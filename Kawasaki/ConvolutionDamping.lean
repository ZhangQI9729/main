import Kawasaki.ConvolutionTrace

/-! Bounded Fourier multiplier for the past tail, using the spectral gap on mean-zero fields. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {Z : Ω → C(Window T,Spectrum)} {m p n : ℕ}
open scoped ComplexConjugate
variable {Y : ℝ → Ω → FourierL2} {u : ℝ} {k : Frequency}

def gap (ν : ℝ) := ν * (4*π^2)^2

def attenuation (ν τ : ℝ) (k : Frequency) :=
  if k = 0 then 0 else exp (-(ν * omega k ^ 2 * max τ 0))

theorem attenuation_abs (hν : 0 < ν) (τ : ℝ) (k : Frequency) :
    |attenuation ν τ k| ≤ exp (-(gap ν * max τ 0)) := by
  unfold attenuation
  split
  · rw [abs_zero]; positivity
  next hk =>
    rw [abs_of_pos (exp_pos _),exp_le_exp,neg_le_neg_iff,gap]
    have he := lowest_omega hk
    gcongr

theorem multiplier_bound (hν : 0 < ν) (τ : ℝ) (x : FourierL2) (S : Finset Frequency) :
    ∑ k ∈ S, ‖(attenuation ν τ k:ℂ) * x k‖^2 ≤ (exp (-(gap ν * max τ 0))*‖x‖)^2 := by
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (partial_square x S) (sq_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (attenuation_abs hν τ k) 2)
    (sq_nonneg _)

def tail (hν : 0 < ν) (τ : ℝ) (x : FourierL2) : FourierL2 :=
  ⟨fun k => (attenuation ν τ k:ℂ) * x k,memℓp_gen' (by
    simpa only [ENNReal.toReal_ofNat,rpow_two] using multiplier_bound hν τ x)⟩

theorem tail_norm (hν : 0 < ν) (τ : ℝ) (x : FourierL2) :
    ‖tail hν τ x‖ ≤ exp (-(gap ν * max τ 0))*‖x‖ := by
  refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) ?_
  intro S
  rw [ENNReal.toReal_ofNat,rpow_two]
  simp only [rpow_two]
  exact multiplier_bound hν τ x S

theorem tail_cont (hν : 0 < ν) (τ : ℝ) : Continuous (tail hν τ) := by
  have hh : LipschitzWith ⟨exp (-(gap ν * max τ 0)),by positivity⟩ (tail hν τ) := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    have he : tail hν τ x-tail hν τ y = tail hν τ (x-y) := by
      apply Subtype.ext
      funext k
      exact (mul_sub _ _ _).symm
    rw [he]
    exact tail_norm hν τ _
  exact hh.continuous

end Kawasaki.Convolution

