import Kawasaki.Lattice

/-! Detailed balance, generator, Dirichlet form and exact current for arbitrary finite bonds. -/
open Finset Real
noncomputable section
namespace Kawasaki.Kac

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Kac I) (β : ℝ) (m : ℤ)

def weight (σ : Config I) : ℝ :=
  if mag σ = m then exp (-β * k.energy σ) else 0

def part : ℝ := ∑ σ, k.weight β m σ

def gibbs (σ : Config I) : ℝ := k.weight β m σ / k.part β m

omit [DecidableEq I] in
theorem weight_nonneg (σ : Config I) : 0 ≤ k.weight β m σ := by
  unfold weight
  split
  · exact (exp_pos _).le
  · exact le_rfl

theorem part_pos (hm : |m| ≤ (Fintype.card I : ℤ))
    (hp : m ≡ (Fintype.card I : ℤ) [ZMOD 2]) : 0 < k.part β m := by
  obtain ⟨σ, hσ⟩ := sector_nonempty (I := I) m hm hp
  exact sum_pos' (fun τ _ => k.weight_nonneg β m τ)
    ⟨σ, mem_univ _, by simp [weight, hσ, exp_pos]⟩

theorem gibbs_nonneg (σ : Config I) : 0 ≤ k.gibbs β m σ :=
  div_nonneg (k.weight_nonneg _ _ _) (sum_nonneg fun τ _ => k.weight_nonneg β m τ)

theorem gibbs_sum (hm : |m| ≤ (Fintype.card I : ℤ))
    (hp : m ≡ (Fintype.card I : ℤ) [ZMOD 2]) : ∑ σ, k.gibbs β m σ = 1 := by
  simp only [gibbs, ← sum_div]
  exact div_self (k.part_pos β m hm hp).ne'

def rate (x y : I) (σ : Config I) : ℝ :=
  1 / (1 + exp (β * (k.energy (exch x y σ) - k.energy σ)))

theorem rate_bounds (x y : I) (σ : Config I) :
    1 / (1 + exp (4 * |β|)) ≤ k.rate β x y σ ∧ k.rate β x y σ < 1 := by
  unfold rate
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    have ha := k.energy_exch_bound x y σ
    have hb := mul_le_mul_of_nonneg_left ha (abs_nonneg β)
    rw [← abs_mul, mul_comm |β|] at hb
    exact add_le_add_right (exp_le_exp.mpr ((le_abs_self _).trans hb)) _
  · exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right 1 (exp_pos _))

private theorem balance_eq (a b : ℝ) :
    exp (-a) * (1 / (1 + exp (b - a))) = 1 / (exp a + exp b) := by
  rw [exp_neg, exp_sub]
  have ha := exp_pos a
  have hb := exp_pos b
  field_simp

theorem balance (x y : I) (σ : Config I) :
    k.gibbs β m σ * k.rate β x y σ =
      k.gibbs β m (exch x y σ) * k.rate β x y (exch x y σ) := by
  simp only [gibbs, weight, rate, exch_exch, mag_exch, div_mul_eq_mul_div]
  by_cases h : mag σ = m
  · simp only [if_pos h, neg_mul, mul_sub, balance_eq]
    rw [add_comm]
  · simp [h]

theorem current_formula (x y : I) (σ : Config I) :
    2 * (k.rate β x y σ * (spin σ x - spin σ y)) =
      spin σ x - spin σ y - (1 - spin σ x * spin σ y) * tanh (β * k.corrected σ x y) := by
  have h (u : ℝ) : 2 / (1 + exp (2 * u)) = 1 - tanh u := by
    rw [tanh_eq, exp_neg, two_mul, exp_add]
    have hu := exp_pos u
    field_simp
    ring
  rw [rate, energy_exch, mul_left_comm β]
  rcases spin_cases σ x with hx | hx <;> rcases spin_cases σ y with hy | hy <;>
    rw [hx, hy] <;> norm_num
  · have h₁ := h (β * k.corrected σ x y)
    rw [div_eq_mul_inv] at h₁
    linarith
  · have h₂ := h (-(β * k.corrected σ x y))
    rw [div_eq_mul_inv, tanh_neg, mul_neg] at h₂
    linarith

variable {B : Type*} [Fintype B] (e : B → I × I) (α : ℝ)

def generator (F : Config I → ℝ) (σ : Config I) : ℝ :=
  (∑ b, k.rate β (e b).1 (e b).2 σ *
      (F (exch (e b).1 (e b).2 σ) - F σ)) / α

@[simp] theorem generator_mag (σ : Config I) :
    k.generator β e α (fun τ => (mag τ : ℝ)) σ = 0 := by
  simp [generator]

theorem dirichlet (F G : Config I → ℝ) :
    -(∑ σ, k.gibbs β m σ * F σ * k.generator β e α G σ) =
    (∑ b, ∑ σ, k.gibbs β m σ * k.rate β (e b).1 (e b).2 σ *
      (F (exch (e b).1 (e b).2 σ) - F σ) * (G (exch (e b).1 (e b).2 σ) - G σ)) /
        (2 * α) := by
  simp only [generator, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm, ← neg_div, ← sum_neg_distrib, div_mul_eq_div_div]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro b _
  let x := (e b).1
  let y := (e b).2
  let f (σ : Config I) := k.gibbs β m σ * F σ * (k.rate β x y σ * (G (exch x y σ) - G σ))
  have re := Equiv.sum_comp (swapCfg x y) f
  have h : (∑ σ, f (exch x y σ)) = ∑ σ, f σ := re
  change -(∑ σ, f σ) = _
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
  rw [show -(∑ σ, f σ) * 2 = -((∑ σ, f σ) + ∑ σ, f (exch x y σ)) by rw [h]; ring,
    ← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro σ _
  dsimp only [f, x, y]
  rw [exch_exch]
  linear_combination F (exch (e b).1 (e b).2 σ) *
    (G σ - G (exch (e b).1 (e b).2 σ)) * k.balance β m (e b).1 (e b).2 σ

theorem invariant (F : Config I → ℝ) :
    (∑ σ, k.gibbs β m σ * k.generator β e α F σ) = 0 := by
  simpa using k.dirichlet β m e α (fun _ => 1) F

theorem reversible (F G : Config I → ℝ) :
    (∑ σ, k.gibbs β m σ * F σ * k.generator β e α G σ) =
    (∑ σ, k.gibbs β m σ * G σ * k.generator β e α F σ) := by
  apply neg_injective
  rw [dirichlet, dirichlet]
  congr 1
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro σ _
  ring

theorem carre_du_champ (F G : Config I → ℝ) (σ : Config I) :
    k.generator β e α (fun τ => F τ * G τ) σ - F σ * k.generator β e α G σ -
      G σ * k.generator β e α F σ =
    (∑ b, k.rate β (e b).1 (e b).2 σ *
      (F (exch (e b).1 (e b).2 σ) - F σ) * (G (exch (e b).1 (e b).2 σ) - G σ)) / α := by
  simp only [generator, ← mul_div_assoc, ← sub_div, mul_sum, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro b _
  ring

end Kawasaki.Kac
