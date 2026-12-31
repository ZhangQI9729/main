import Kawasaki.FourierKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! §2, e:gridsymbol. Exact discrete Laplace eigenvalues, uniform bounds for
the test functions, and convergence at every fixed frequency. -/
open Finset Real Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace Kawasaki
variable {N : ℕ}

def coord (k : Frequency) (i : Fin 2) : ℤ := if i = 0 then k.1 else k.2

def angle (k : Frequency) (i : Fin 2) := π * coord k i

def omega (k : Frequency) := ∑ i, 4 * (angle k i)^2

theorem omega_eq (k : Frequency) :
    omega k = 4 * π^2 * ((k.1:ℝ)^2 + (k.2:ℝ)^2) := by
  simp [omega, angle, coord, Fin.sum_univ_two]
  ring

def omegaGrid (N : ℕ) (k : Frequency) :=
  (∑ i, 4 * sin (angle k i * mesh N)^2) / mesh N ^ 2

theorem mode_axis (k : Frequency) (i : Fin 2) :
    mode (index N k) (axes N i) =
      Complex.exp (((2 * (angle k i * mesh N) : ℝ) : ℂ) * Complex.I) := by
  have he : mode (index N k) (axes N i) =
      ZMod.stdAddChar ((coord k i : ℤ) : ZMod (2*N+1)) := by
    unfold mode index axes coord
    split <;> simp
  rw [he, ZMod.stdAddChar_coe]
  congr 1
  unfold angle mesh
  push_cast
  ring

theorem mode_axis_re (k : Frequency) (i : Fin 2) :
    (mode (index N k) (axes N i)).re = 1 - 2 * sin (angle k i * mesh N)^2 := by
  rw [mode_axis, Complex.exp_ofReal_mul_I_re, cos_two_mul']
  linarith [sin_sq_add_cos_sq (angle k i * mesh N)]

theorem mode_axis_diff (k : Frequency) (i : Fin 2) :
    ‖mode (index N k) (axes N i) - 1‖ ≤ 2 * |angle k i| * mesh N := by
  have hx := mesh_pos N
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, mode_norm,
    Complex.normSq_one, map_one, mul_one, mode_axis_re, mul_pow, mul_pow, sq_abs]
  nlinarith [Real.sin_sq_le_sq (x := angle k i * mesh N)]

theorem grad_wave (k : Frequency) (i : Fin 2) (c : ℂ) (x : Grid N) :
    |grad (mesh N) (axes N i) (wave (index N k) c) x| ≤ ‖c‖ * (2 * |angle k i|) := by
  have hx := mesh_pos N
  rw [grad, abs_div, abs_of_pos hx, div_le_iff₀ hx]
  have he : wave (index N k) c (x+axes N i) - wave (index N k) c x =
      (c * mode (index N k) x * (mode (index N k) (axes N i) - 1)).re := by
    rw [wave, wave, mode_add, ← Complex.sub_re]
    congr 1
    ring
  rw [he]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, norm_mul, mode_norm, mul_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mode_axis_diff _ _) (norm_nonneg _)

theorem lap_wave (k : Frequency) (c : ℂ) (x : Grid N) :
    lap (mesh N) (axes N) (wave (index N k) c) x =
      -omegaGrid N k * wave (index N k) c x := by
  have h (i : Fin 2) :
      wave (index N k) c (x+axes N i) + wave (index N k) c (x-axes N i) -
        2 * wave (index N k) c x =
      -(4 * sin (angle k i * mesh N)^2) * wave (index N k) c x := by
    simp only [wave, mode_add, mode_sub, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, mode_axis_re]
    ring
  unfold lap omegaGrid
  simp_rw [h, neg_mul, sum_neg_distrib, ← sum_mul]
  ring

theorem omegaGrid_pos (N : ℕ) (k : Frequency) : 0 ≤ omegaGrid N k :=
  div_nonneg (sum_nonneg fun _ _ => by positivity) (sq_nonneg _)

theorem omegaGrid_le (N : ℕ) (k : Frequency) : omegaGrid N k ≤ omega k := by
  have h := mesh_pos N
  rw [omegaGrid, div_le_iff₀ (by positivity : 0 < mesh N ^ 2), omega, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left Real.sin_sq_le_sq (by norm_num)

theorem lap_wave_bound (k : Frequency) (c : ℂ) (x : Grid N) :
    |lap (mesh N) (axes N) (wave (index N k) c) x| ≤ omega k * ‖c‖ := by
  rw [lap_wave, abs_mul, abs_neg, abs_of_nonneg (omegaGrid_pos _ _)]
  exact mul_le_mul (omegaGrid_le _ _) (wave_abs _ _ _) (abs_nonneg _)
    ((omegaGrid_pos N _).trans (omegaGrid_le _ _))

theorem omegaGrid_sinc (N : ℕ) (k : Frequency) :
    omegaGrid N k = ∑ i, 4 * (angle k i)^2 * sinc (angle k i * mesh N)^2 := by
  have he := mesh_pos N
  rw [omegaGrid, sum_div]
  refine sum_congr rfl fun i _ => ?_
  by_cases hz : angle k i = 0
  · simp [hz]
  rw [sinc_of_ne_zero (mul_ne_zero hz he.ne')]
  field_simp

theorem omegaGrid_tendsto (k : Frequency) :
    Tendsto (fun N => omegaGrid N k) atTop (𝓝 (omega k)) := by
  simp_rw [omegaGrid_sinc, omega]
  apply tendsto_finset_sum
  intro i _
  have h := (continuous_sinc.tendsto _).comp (mesh_tendsto.const_mul (angle k i))
  rw [mul_zero, sinc_zero] at h
  simpa using (h.pow 2).const_mul (4 * (angle k i)^2)

end Kawasaki

