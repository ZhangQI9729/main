import Kawasaki.AnnularPowers

/-! The inverse-temperature deviation is eventually smaller than u in both
regimes. The logarithmic counterterm is retained in the critical case. -/
open Filter Real
open scoped Topology
noncomputable section
namespace Kawasaki
variable {size : ℕ → ℕ} {g b a d A L : ℝ} {β Λ C : ℕ → ℝ}

def ThermalTemperature (size : ℕ → ℕ) (β : ℕ → ℝ) (g b : ℝ) :=
  ∀ᶠ n in atTop, |β n-1| ≤ annularError g b (mesh (size n))

theorem temperature_small (hg : 0 < g) (hb : 1/2 ≤ b)
    (hβ : ∀ᶠ n in atTop, β n-1 = Λ n * mesh (size n) ^ (2-2*b))
    (h : Tendsto (fun n => mesh (size n) ^ ((1-b)/2) * Λ n) atTop (𝓝 0)) :
    ThermalTemperature size β g b := by
  have ht := h.abs
  rw [abs_zero] at ht
  filter_upwards [hβ,ht.eventually (ge_mem_nhds (by positivity : 0 < 1/g^2))]
    with n heq hle
  have he := mesh_pos (size n)
  have he' : β n-1 = mesh (size n) ^ ((1-b)/2) * Λ n *
      mesh (size n) ^ annularExponent b := by
    rw [heq, mul_comm _ (Λ n), mul_assoc, ← Real.rpow_add he,
      show (1-b)/2+annularExponent b = 2-2*b by unfold annularExponent; ring]
  rw [he', abs_mul, abs_of_pos (Real.rpow_pos_of_pos he (annularExponent b))]
  apply le_trans (mul_le_mul hle (annularError_lower hg hb he (mesh_le_one _))
    (by positivity) (by positivity))
  exact le_of_eq (by field_simp)

theorem critical_thermal (hn : Tendsto size atTop atTop) (hg : 0 < g)
    (hC : ∀ᶠ n in atTop, |C n| ≤ L * (1 + |log (mesh (size n))|))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n))) (C n) A) :
    ThermalTemperature size β g (1/2) := by
  have hr : 0 < (1-(1/2:ℝ))/2 := by norm_num
  apply temperature_small (Λ := fun n => d^2*C n + 2*A*a) hg le_rfl
  · filter_upwards [hβ] with n h
    rw [h, critical_beta_power (mesh_pos _),
      show (2:ℝ)-2*(1/2) = 1 by norm_num, Real.rpow_one]; ring
  have hh := ((small_log_power (mesh_tendsto.comp hn) (fun _ => mesh_pos _) hC hr).const_mul
    (d^2)).add (((mesh_pow hr).comp hn).mul_const (2*A*a))
  rw [mul_zero, zero_mul, add_zero] at hh
  exact hh.congr' (Eventually.of_forall fun n => by simp only [Function.comp_apply]; ring)

theorem stable_thermal (hn : Tendsto size atTop atTop) (hg : 0 < g) (ha : 0 < a)
    (hb : 1/2 ≤ b) (hb' : b < 1)
    (ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A)) : ThermalTemperature size β g b := by
  refine temperature_small (Λ := fun n => 2*a*tempScale (mesh (size n))
    (accel a b (mesh (size n))) (β n)) hg hb ?_ ?_
  · filter_upwards with n
    have he := mesh_pos (size n)
    have hα : 0 < accel a b (mesh (size n)) := by unfold accel; positivity
    rw [mul_right_comm, mul_assoc (2:ℝ) a, ← accel_over_mesh he a b, tempScale]
    field_simp
  · simpa only [zero_mul] using
      ((mesh_pow (by linarith : 0 < (1-b)/2)).comp hn).mul (ht.const_mul (2*a))

end Kawasaki
