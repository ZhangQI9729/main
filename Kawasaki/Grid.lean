import Kawasaki.HeatBath

/-! §§1, 2 and 5. Discrete grid translations and the exchange increments. -/
open Finset
noncomputable section
namespace Kawasaki

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Counting-measure convolution, including the excluded diagonal. -/
def kernel (κ : G → ℝ) (he : ∀ z, κ (-z) = κ z) (h0 : κ 0 = 0)
    (hk : ∀ z, 0 ≤ κ z) (h1 : ∑ z, κ z = 1) : Kac G where
  K x y := κ (x - y)
  symm x y := by rw [← neg_sub y x, he]
  diag x := by simp [h0]
  nonneg _ _ := hk _
  mass x := (Equiv.sum_comp (Equiv.subLeft x) κ).trans h1

def grad (ε : ℝ) (a : G) (g : G → ℝ) (x : G) := (g (x+a) - g x) / ε

def lap (ε : ℝ) (v : Fin 2 → G) (g : G → ℝ) (x : G) :=
  (∑ a, (g (x+v a) + g (x-v a) - 2 * g x)) / ε^2

def gridPair (ε : ℝ) (f g : G → ℝ) := ε^2 * ∑ x, f x * g x

def bonds (v : Fin 2 → G) (e : G × Fin 2) : G × G := (e.1, e.1 + v e.2)

def axes (N : ℕ) : Fin 2 → Grid N := fun a => if a = 0 then (1,0) else (0,1)

theorem grid_sbp_one (a : G) (f g : G → ℝ) :
    -(∑ x, f x * (g (x+a) + g (x-a) - 2 * g x)) =
      ∑ x, (f (x+a) - f x) * (g (x+a) - g x) := by
  have hshift : ∑ x, f (x+a) * g (x+a) = ∑ x, f x * g x :=
    Equiv.sum_comp (Equiv.addRight a) (fun x => f x * g x)
  have hback : ∑ x, f (x+a) * g x = ∑ x, f x * g (x-a) := by
    simpa using (Equiv.sum_comp (Equiv.addRight a) (fun x => f x * g (x-a)))
  simp only [sub_mul, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, hshift, hback]
  simp_rw [← mul_assoc, mul_comm (f _) (2:ℝ), mul_assoc (2:ℝ), ← mul_sum]
  ring

theorem grid_sbp (ε : ℝ) (v : Fin 2 → G) (f g : G → ℝ) :
    -gridPair ε f (lap ε v g) = ∑ a, gridPair ε (grad ε (v a) f) (grad ε (v a) g) := by
  unfold gridPair lap grad
  simp only [div_mul_div_comm, ← sq]
  simp only [← mul_div_assoc, ← sum_div, ← mul_sum]
  simp_rw [mul_sum _ _ (f _)]
  rw [sum_comm]
  simp_rw [← grid_sbp_one, sum_neg_distrib]
  ring

namespace Kac
variable (k : Kac G)

def TranslationInvariant : Prop := ∀ x y a, k.K (x+a) (y+a) = k.K x y

theorem apply_shift (h : k.TranslationInvariant) (a : G) (f : G → ℝ) (x : G) :
    k.apply f (x+a) = k.apply (fun y => f (y+a)) x := by
  unfold apply
  rw [← Equiv.sum_comp (Equiv.addRight a) (fun y => k.K (x+a) y * f y)]
  unfold TranslationInvariant at h
  simp [h]

theorem apply_grad (h : k.TranslationInvariant) (a : G) (ε : ℝ) (f : G → ℝ) :
    k.apply (grad ε a f) = grad ε a (k.apply f) := by
  funext x
  rw [grad, apply_shift k h]
  simp [apply, grad, mul_sub, ← mul_div_assoc, sum_sub_distrib, ← sum_div]

theorem apply_lap (h : k.TranslationInvariant) (v : Fin 2 → G) (ε : ℝ) (f : G → ℝ) :
    k.apply (lap ε v f) = lap ε v (k.apply f) := by
  funext x
  unfold lap
  simp_rw [sub_eq_add_neg _ (v _), apply_shift k h]
  unfold apply
  simp only [← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro y _
  ring
end Kac

theorem kernel_invariant (κ : G → ℝ) (he : ∀ z, κ (-z) = κ z) (h0 : κ 0 = 0)
    (hk : ∀ z, 0 ≤ κ z) (h1 : ∑ z, κ z = 1) :
    (kernel κ he h0 hk h1).TranslationInvariant := by
  intro x y a
  simp [kernel]

namespace Kac
variable {I : Type*} [Fintype I] (k : Kac I)

def fieldTest (ε δ : ℝ) (φ : I → ℝ) (σ : Config I) :=
  ε^2 * ∑ x, k.field σ x / δ * φ x

theorem fieldTest_eq (ε δ : ℝ) (φ : I → ℝ) (σ : Config I) :
    k.fieldTest ε δ φ σ = ε^2 / δ * ∑ x, spin σ x * k.apply φ x := by
  unfold fieldTest field
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  rw [k.apply_symm (spin σ) φ, ← mul_div_assoc]
  simp_rw [mul_comm (φ _)]

variable [DecidableEq I]

theorem fieldTest_incr (ε δ : ℝ) (φ : I → ℝ) (σ : Config I) (x y : I) :
    k.fieldTest ε δ φ (exch x y σ) - k.fieldTest ε δ φ σ =
    ε^2 / δ * (spin σ x - spin σ y) * (k.apply φ y - k.apply φ x) := by
  rw [fieldTest_eq, fieldTest_eq, ← mul_sub, exchange_linear]
  ring

theorem fieldTest_grad [AddCommGroup I] (ε δ : ℝ) (hε : ε ≠ 0) (φ : I → ℝ)
    (σ : Config I) (x a : I) :
    k.fieldTest ε δ φ (exch x (x+a) σ) - k.fieldTest ε δ φ σ =
    ε^3 / δ * (spin σ x - spin σ (x+a)) * grad ε a (k.apply φ) x := by
  rw [fieldTest_incr, grad]
  field_simp

def current (β : ℝ) (σ : Config I) (x y : I) :=
  k.rate β x y σ * (spin σ x - spin σ y)

variable [AddCommGroup I]

theorem microdrift (v : Fin 2 → I) (β α ε δ : ℝ) (hε : ε ≠ 0) (φ : I → ℝ) (σ : Config I) :
    k.generator β (bonds v) α (k.fieldTest ε δ φ) σ =
      ε^3 / (α * δ) * ∑ x, ∑ a, k.current β σ x (x+v a) * grad ε (v a) (k.apply φ) x := by
  rw [generator, Fintype.sum_prod_type]
  simp only [bonds, fieldTest_grad k ε δ hε, current, sum_div, mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro a _
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Finite-state predictable bracket integrand, before the stochastic compensation step. -/
theorem fieldTest_bracket (v : Fin 2 → I) (β α ε δ : ℝ) (hε : ε ≠ 0)
    (φ ψ : I → ℝ) (σ : Config I) :
    let F := k.fieldTest ε δ φ
    let J := k.fieldTest ε δ ψ
    let L := k.generator β (bonds v) α
    L (fun τ => F τ * J τ) σ - F σ * L J σ - J σ * L F σ =
      ε^6 / (α * δ^2) * ∑ x, ∑ a, k.rate β x (x+v a) σ *
        (spin σ x - spin σ (x+v a))^2 * grad ε (v a) (k.apply φ) x *
        grad ε (v a) (k.apply ψ) x := by
  dsimp only
  rw [carre_du_champ, Fintype.sum_prod_type]
  simp only [bonds, fieldTest_grad k ε δ hε, sum_div, mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro a _
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

theorem continuity_eq (v : Fin 2 → I) (β α : ℝ) (σ : Config I) (x : I) :
    k.generator β (bonds v) α (fun τ => spin τ x) σ =
    (∑ a, (k.current β σ (x-v a) x - k.current β σ x (x+v a))) / α := by
  have h (y z : I) : k.rate β y z σ * (spin (exch y z σ) x - spin σ x) =
      (if x = z then k.current β σ y z else 0) - (if x = y then k.current β σ y z else 0) := by
    rw [spin_exch, Equiv.swap_apply_def]
    unfold current
    by_cases hxy : x = y
    · subst y
      by_cases hxz : x = z
      · subst z; simp
      · simp [hxz]; ring
    · by_cases hxz : x = z
      · subst z; simp [hxy]
      · simp [hxy,hxz]
  rw [generator, Fintype.sum_prod_type, sum_comm]
  simp only [bonds, h, sum_sub_distrib, ← sub_eq_iff_eq_add, Fintype.sum_ite_eq, sub_add_cancel]

end Kac
end Kawasaki
