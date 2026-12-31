import Kawasaki.Scales
import Kawasaki.Lattice
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Exact lattice powers and one-sided estimates with the floor in e:L retained. -/
open Real Filter
open scoped Topology
noncomputable section
namespace Kawasaki
def mesh (N : ℕ) : ℝ := (2 * (N:ℝ) + 1)⁻¹

theorem mesh_pos (N : ℕ) : 0 < mesh N := by unfold mesh; positivity

theorem mesh_le_one (N : ℕ) : mesh N ≤ 1 := by
  unfold mesh
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))

theorem mesh_card (N : ℕ) : (Fintype.card (Grid N) : ℝ) = (mesh N ^ 2)⁻¹ := by
  rw [grid_card, mesh, inv_pow, inv_inv]
  push_cast
  rfl

theorem mesh_tendsto : Tendsto mesh atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => 2 * (N:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun N : ℕ => (N:ℝ)) (fun N => by
      linarith [Nat.cast_nonneg (α := ℝ) N]) tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp h

theorem mesh_pow {p : ℝ} (hp : 0 < p) :
    Tendsto (fun N => mesh N ^ p) atTop (𝓝 0) := by
  simpa only [Real.zero_rpow hp.ne'] using mesh_tendsto.rpow_const (Or.inr hp.le)

def currentScale (a d b ε : ℝ) := ε^3 * (ε^2)⁻¹ / (accel a b ε * amplitude d b ε)
def annularError (g b ε : ℝ) := ((rangeParam g b ε * annulus b ε)^2)⁻¹
def lossExponent (b : ℝ) := (7*b - 3)/4

variable {ε a d g b ζ : ℝ}

theorem scale_positive (ha : 0 < a) (hd : 0 < d) (hε : 0 < ε) (b : ℝ) :
    0 < currentScale a d b ε := by unfold currentScale accel amplitude; positivity

theorem scale_power (hε : 0 < ε) (a d b : ℝ) :
    currentScale a d b ε = (a*d)⁻¹ * ε ^ (b-3) := by
  unfold currentScale accel amplitude
  rw [show ε^3 * (ε^2)⁻¹ = ε by field_simp]
  rw [show b-3 = 1 - ((4-2*b)+b) by ring, Real.rpow_sub hε 1, Real.rpow_one, Real.rpow_add hε]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem noise_balance (hε : 0 < ε) (a d b : ℝ) :
    ε^6 * (ε^2)⁻¹ / (accel a b ε * amplitude d b ε ^ 2) = 1 / (a*d^2) := by
  have hp : ε ^ (4-2*b) * (ε^b)^2 = ε^4 := by
    rw [← Real.rpow_mul_natCast hε.le, ← Real.rpow_add hε]
    norm_num
    rw [show 4-2*b+b*2 = (4:ℝ) by ring]
    norm_cast
  unfold accel amplitude
  rw [mul_pow, mul_mul_mul_comm, hp]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

theorem acceleration_power (hε : 0 < ε) (ha : 0 ≤ a) (b : ℝ) :
    √(accel a b ε / (ε^2)⁻¹) = √a * ε ^ (3-b) := by
  rw [accel, div_inv_eq_mul, mul_assoc, ← Real.rpow_two,
    ← Real.rpow_add hε, show 4-2*b+2 = (3-b) * (↑(2:ℕ) : ℝ) by push_cast; ring,
    Real.rpow_mul_natCast hε.le, Real.sqrt_mul ha, Real.sqrt_sq (by positivity)]

theorem annulus_lower (hb : 1/2 ≤ b) (hε : 0 < ε) (h1 : ε ≤ 1) :
    ε ^ (-(3+b)/4) ≤ 2 * annulus b ε := by
  have h : (1:ℝ) ≤ annulus b ε := by exact_mod_cast annulus_pos hb hε h1
  unfold annulus at *
  linarith [Nat.lt_floor_add_one (ε ^ (-(3+b)/4))]

theorem annulus_inverse (hb : 1/2 ≤ b) (hε : 0 < ε) (h1 : ε ≤ 1) :
    ((annulus b ε : ℝ)^2)⁻¹ ≤ 4 * ε ^ ((3+b)/2) := by
  have hl := annulus_pos hb hε h1
  have h := pow_le_pow_left₀ (by positivity) (annulus_lower hb hε h1) 2
  rw [← Real.rpow_mul_natCast hε.le,
    show -(3+b)/4 * (↑(2:ℕ) : ℝ) = -((3+b)/2) by push_cast; ring,
    Real.rpow_neg hε.le, mul_pow] at h
  field_simp at h ⊢
  linarith

theorem scale_six (hε : 0 < ε) (a d g b : ℝ) :
    currentScale a d b ε * rangeParam g b ε ^ 6 =
      ((a*d)⁻¹ * g^6) * ε ^ (7*b-3) := by
  rw [scale_power hε, rangeParam, mul_pow, mul_mul_mul_comm, ← Real.rpow_mul_natCast hε.le,
    ← Real.rpow_add hε]
  congr 2
  push_cast
  ring

theorem scale_thermal (hε : 0 < ε) (hg : 0 < g) (a d b : ℝ) :
    currentScale a d b ε * (rangeParam g b ε ^ 4 * annularError g b ε) =
      currentScale a d b ε * rangeParam g b ε ^ 2 * ((annulus b ε : ℝ)^2)⁻¹ := by
  have hγ : 0 < rangeParam g b ε := by unfold rangeParam; positivity
  unfold annularError
  rw [mul_pow, mul_inv_rev]
  field_simp

theorem scale_variation (ha : 0 < a) (hd : 0 < d)
    (hb : 1/2 ≤ b) (hε : 0 < ε) (h1 : ε ≤ 1) (g : ℝ) :
    currentScale a d b ε * rangeParam g b ε ^ 2 * ((annulus b ε : ℝ)^2)⁻¹ ≤
      (4*(a*d)⁻¹*g^2) * ε ^ ((7*b-3)/2) := by
  have hl := scale_positive ha hd hε b
  refine (mul_le_mul_of_nonneg_left (annulus_inverse hb hε h1) (by positivity)).trans ?_
  rw [scale_power hε, rangeParam, mul_pow, mul_mul_mul_comm _ _ (g^2),
    mul_mul_mul_comm _ _ 4, ← Real.rpow_mul_natCast hε.le, ← Real.rpow_add hε,
    ← Real.rpow_add hε, show b-3+b*(↑(2:ℕ) : ℝ)+(3+b)/2 = (7*b-3)/2 by push_cast; ring]
  exact le_of_eq (by ring)

theorem scale_moving (ha : 0 < a) (hd : 0 < d) (hε : 0 < ε) (g b : ℝ) :
    currentScale a d b ε * rangeParam g b ε ^ 2 * annulus b ε *
      √(accel a b ε / (ε^2)⁻¹) ≤
      ((a*d)⁻¹*g^2*√a) * ε ^ lossExponent b := by
  have hl := scale_positive ha hd hε b
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.floor_le (by positivity : 0 ≤ ε ^ (-(3+b)/4))) (by positivity)) (sqrt_nonneg _)).trans ?_
  rw [scale_power hε, rangeParam, mul_pow, acceleration_power hε ha.le, mul_mul_mul_comm _ _ (g^2),
    mul_mul_mul_comm _ _ (√a), ← mul_assoc, mul_right_comm _ _ (√a)]
  rw [← Real.rpow_mul_natCast hε.le]
  have he : ε ^ lossExponent b =
      ε ^ (b-3) * ε ^ (b*(↑(2:ℕ) : ℝ)) * ε ^ (-(3+b)/4) * ε ^ (3-b) := by
    rw [← Real.rpow_add hε, ← Real.rpow_add hε, ← Real.rpow_add hε]
    congr 1; unfold lossExponent; push_cast; ring
  rw [he]
  exact le_of_eq (by ring)

def currentCoefficient (a d g A Q : ℝ) :=
  2 * A * Q * (4 * (a*d)⁻¹ * g^2 + (a*d)⁻¹ * g^2 * √a) +
    500 * ((a*d)⁻¹ * g^6 + 4 * (a*d)⁻¹ * g^2)

/-- The quantitative rate in e:pair and e:current. The power loss occurs once. -/
theorem scale_errors (ha : 0 < a) (hd : 0 < d) (hg : 0 < g)
    (hb : 1/2 ≤ b) (hε : 0 < ε) (h1 : ε ≤ 1) {A Q M : ℝ}
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hM : 0 ≤ M) (ζ : ℝ) :
    let γ := rangeParam g b ε
    let L : ℝ := annulus b ε
    let S := M * ε ^ (-ζ)
    currentScale a d b ε *
      (2 * (A * (Q * γ^2 * S) * ((L^2)⁻¹ + L * √(accel a b ε / (ε^2)⁻¹))) +
        500 * (γ^6 + γ^4 * annularError g b ε) * S) ≤
      currentCoefficient a d g A Q * M * ε ^ (lossExponent b - ζ) := by
  dsimp only
  have h₁ := (scale_variation ha hd hb hε h1 g).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε h1
      (by unfold lossExponent; linarith : lossExponent b ≤ (7*b-3)/2)) (by positivity))
  have h₂ := scale_moving ha hd hε g b
  have h₃ := (scale_six hε a d g b).le.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε h1
      (by unfold lossExponent; linarith : lossExponent b ≤ 7*b-3)) (by positivity))
  have h₄ := (scale_thermal hε hg a d b).le.trans h₁
  have h := mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ 2*A*Q))
    (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by norm_num : (0:ℝ) ≤ 500)))
    (by positivity : 0 ≤ M * ε ^ (-ζ))
  unfold currentCoefficient
  rw [sub_eq_add_neg (lossExponent b), Real.rpow_add hε (lossExponent b)]
  linarith only [h]

end Kawasaki

