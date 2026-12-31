import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The scaling from e:scales and the actual floor and ceiling in §5. -/
open Real
noncomputable section
namespace Kawasaki

def accel (a b ε : ℝ) := a * ε ^ (4 - 2*b)
def amplitude (d b ε : ℝ) := d * ε ^ b
def rangeParam (g b ε : ℝ) := g * ε ^ b
def annulus (b ε : ℝ) : ℕ := ⌊ε ^ (-(3+b)/4)⌋₊
def blocks (L : ℕ) : ℕ := ⌈√(2 * (L : ℝ))⌉₊

variable {b ε ζ g : ℝ}

theorem loss_choice (hb : 1/2 ≤ b) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < (7*b - 3)/8 ∧ (1/2 < b → ζ < 4*b - 2) := by
  by_cases h : 1/2 < b
  · obtain ⟨ζ,hζ,hle⟩ := exists_between
      (lt_min (by linarith : 0 < (7*b-3)/8) (by linarith : 0 < 4*b-2))
    exact ⟨ζ, hζ, (lt_min_iff.mp hle).1, fun _ => (lt_min_iff.mp hle).2⟩
  exact ⟨(7*b-3)/16, by linarith, by linarith, fun h' => False.elim (h h')⟩

theorem annulus_pos (hb : 1/2 ≤ b) (hε : 0 < ε) (h1 : ε ≤ 1) :
    0 < annulus b ε :=
  Nat.floor_pos.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε h1 (by linarith))

theorem block_bounds {L : ℕ} (hl : 0 < L) :
    0 < blocks L ∧ 2*L ≤ (blocks L)^2 ∧ ((blocks L : ℝ)^2 ≤ 8 * L) := by
  have hu : (1 : ℝ) ≤ L := by exact_mod_cast hl
  have h : (1 : ℝ) ≤ √(2 * (L : ℝ)) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hsq : (√(2 * (L : ℝ)))^2 = 2 * L := Real.sq_sqrt (by positivity)
  refine ⟨Nat.ceil_pos.mpr (by positivity), ?_, ?_⟩
  · have he := pow_le_pow_left₀ (sqrt_nonneg _) (Nat.le_ceil (√(2 * (L : ℝ)))) 2
    rw [hsq] at he
    change 2 * (L : ℝ) ≤ (blocks L : ℝ)^2 at he
    exact_mod_cast he
  · have ht : (blocks L : ℝ) ≤ 2 * √(2 * (L : ℝ)) :=
      (Nat.ceil_lt_add_one (sqrt_nonneg _)).le.trans (by linarith)
    exact (pow_le_pow_left₀ (by positivity) ht 2).trans (by rw [mul_pow, hsq]; linarith)

/-- Exact exponent for the square of the first error in the energy ratio. -/
theorem annulus_field_sq (hε : 0 < ε) (b g ζ : ℝ) :
    (annulus b ε : ℝ) * (rangeParam g b ε * ε ^ (-ζ))^2 ≤
      g^2 * ε ^ ((7*b-3)/4 - 2*ζ) := by
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le
    (by positivity : 0 ≤ ε ^ (-(3+b)/4))) (sq_nonneg _)).trans ?_
  rw [show (7*b-3)/4 - 2*ζ = -(3+b)/4 + (b + -ζ) * (↑(2:ℕ) : ℝ) by push_cast; ring,
    Real.rpow_add hε, Real.rpow_mul_natCast hε.le, Real.rpow_add hε]
  unfold rangeParam
  exact le_of_eq (by ring)

theorem blocks_field (hb : 1/2 ≤ b) (hε : 0 < ε) (h1 : ε ≤ 1) (hg : 0 ≤ g)
    (hζ : ζ ≤ (7*b-3)/8) :
    (16 * (blocks (annulus b ε) : ℝ) + 16) * (rangeParam g b ε * ε ^ (-ζ)) ≤
      96 * g := by
  let L := annulus b ε
  let t := blocks L
  let R := rangeParam g b ε * ε ^ (-ζ)
  obtain ⟨ht, _, hts⟩ := block_bounds (annulus_pos hb hε h1)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hR : 0 ≤ R := by unfold R rangeParam; positivity
  have he : ε ^ ((7*b-3)/4 - 2*ζ) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hε h1
      (by linarith : 0 ≤ (7*b-3)/4 - 2*ζ)
  have hs : L * R^2 ≤ g^2 :=
    (annulus_field_sq hε b g ζ).trans (mul_le_of_le_one_right (sq_nonneg _) he)
  have h : (t : ℝ) * R ≤ 3 * g := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hts (sq_nonneg R)).trans
      (by change 8 * (L : ℝ) * R^2 ≤ _; nlinarith [sq_nonneg g])
  change (16 * (t : ℝ) + 16) * R ≤ _
  nlinarith [mul_le_mul_of_nonneg_right ht' hR]

end Kawasaki

