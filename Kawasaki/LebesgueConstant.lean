import Kawasaki.Dirichlet

/-! §2, l:extgrid. Bound the Lebesgue constant of trigonometric
interpolation by a squared logarithm and then by every positive power. -/
open Finset Real
noncomputable section
namespace Kawasaki

theorem sum_profile (N : ℕ) :
    ∑ m ∈ intBand N, harmonicProfile m = 4*(harmonic (N+1) : ℝ) - 2 := by
  induction N with
  | zero => norm_num [harmonic,harmonicProfile]
  | succ n ih =>
    rw [intBand_succ,ih]
    have he : (-(n:ℤ)-1).natAbs = n+1 := by omega
    have he' : ((n:ℤ)+1).natAbs = n+1 := by omega
    rw [harmonicProfile,harmonicProfile,he,he',harmonic_succ (n+1)]
    push_cast
    rw [add_comm (1:ℝ) ((n:ℝ)+1)]
    ring

theorem sum_profile_le (N : ℕ) :
    ∑ m ∈ intBand N, harmonicProfile m ≤ 4 * (1+log (2*N+1)) := by
  rw [sum_profile]
  have ht := harmonic_le_one_add_log (N+1)
  push_cast at ht
  linarith [Real.log_le_log (by positivity : 0 < (N:ℝ)+1)
    (by linarith : (N:ℝ)+1 ≤ 2*N+1)]

theorem evalMoment_one (N : ℕ) (v : Torus) :
    evalMoment N (fun _ => 1) 0 v ≤ (4 * (1+log (2*N+1)))^2 := by
  obtain ⟨x,hx⟩ := nearest_grid N v
  simp only [evalMoment,Real.rpow_zero,mul_one]
  rw [← Equiv.sum_comp (Equiv.addRight x)
    (fun y => ‖evalKernel N (fun _ => 1) (v-gridPoint y)‖)]
  let u (k : Frequency) := harmonicProfile k.1 * harmonicProfile k.2
  have hb (z : Grid N) : ‖evalKernel N (fun _ => 1) (v-gridPoint (z+x))‖ ≤ u (centered z) := by
    rw [dirichlet_product]
    have he := mesh_pos N
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
    exact mul_le_mul (dirichlet_shift hx z 0) (dirichlet_shift hx z 1) (by positivity)
      (by unfold harmonicProfile; positivity)
  apply (sum_le_sum (s := univ) fun z _ => hb z).trans
  rw [sum_centered N u]
  have he : ∑ k ∈ freqBox N, u k = (∑ m ∈ intBand N, harmonicProfile m)^2 := by
    rw [freqBox, sum_product,sq,sum_mul_sum]
    rfl
  rw [he]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by unfold harmonicProfile; positivity)
    (sum_profile_le N) 2

theorem extension_log {N : ℕ} {f : Grid N → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖extension f‖ ≤ (4 * (1+log (2*N+1)))^2 * B := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro v
  simpa only [gridOp_one] using gridOp_eval_le v (evalMoment_one N v) hB hf

theorem log_power {x η : ℝ} (hx : 1 ≤ x) (hη : 0 < η) :
    (4*(1+log x))^2 ≤ (4*(1+2/η))^2 * x^η := by
  have hp : 0 < x := by linarith
  have ht := Real.log_le_rpow_div hp.le (half_pos hη)
  have hl := Real.one_le_rpow hx (half_pos hη).le
  have he : x^η = (x^(η/2))^2 := by
    rw [← Real.rpow_mul_natCast hp.le]; norm_num
  rw [he,← mul_pow]
  apply pow_le_pow_left₀ (by have := Real.log_nonneg hx; positivity)
  have hh : x^(η/2)/(η/2) = 2/η*x^(η/2) := by field_simp
  linarith

theorem extension_power {N : ℕ} {f : Grid N → ℂ} {B η : ℝ} (hη : 0 < η)
    (hB : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖extension f‖ ≤ (4*(1+2/η))^2 * (2*N+1:ℝ)^η * B :=
  (extension_log hB hf).trans
    (mul_le_mul_of_nonneg_right (log_power (by linarith) hη) hB)

end Kawasaki
