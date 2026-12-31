import Kawasaki.CurrentLimit

/-! §6, l:covariation. One endpoint suffices to replace the local
quadratic jump rate by one. -/
open Finset Real
noncomputable section
namespace Kawasaki.Kac
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : Kac G) (β : ℝ) (p : G → ℝ) (a : G)

def bracketErr (x y : G) (σ : Config G) :=
  k.rate β x y σ * (spin σ x - spin σ y)^2 - 1

omit [AddCommGroup G] in
theorem bracket_identity (x y : G) (σ : Config G) :
    k.bracketErr β x y σ = -spin σ x * spin σ y -
      (spin σ x-spin σ y)*tanh (β*k.corrected σ x y) := by
  have he := k.current_formula β x y σ
  rw [bracketErr]
  rcases spin_cases σ x with hx|hx <;> rcases spin_cases σ y with hy|hy <;>
    rw [hx,hy] at he ⊢ <;> linarith

def bracketRem (x y : G) (σ : Config G) :=
  -(k.therm β σ x + k.damp β σ x * k.barEta p β σ x) * spin σ y -
    (spin σ x-spin σ y)*tanh (β*k.corrected σ x y)

def bracketAverage (φ : G → ℝ) (σ : Config G) :=
  (∑ x, φ x * k.bracketErr β x (x+a) σ) / Fintype.card G

theorem bracket_split (φ : G → ℝ) :
    k.bracketAverage β a φ =
      (fun σ => (∑ x, φ x * k.bracketRem β p x (x+a) σ) / Fintype.card G) -
      k.endpoint β p φ (fun x σ => spin σ (x+a)) := by
  funext σ
  simp only [bracketAverage,Pi.sub_apply,endpoint,← sub_div,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [k.bracket_identity,bracketRem,eta]
  ring

variable {k β p a} {W : Config G → ℝ} {γ u : ℝ}

omit [DecidableEq G] in
theorem Thermal.bracket_rem (h : k.Thermal β p a γ u W) (x : G) (σ : Config G) :
    |k.bracketRem β p x (x+a) σ| ≤ (8*γ) * |W σ| := by
  have hg := h.g0
  have hw := h.W_nonneg σ
  have hx := k.therm_small β h.temp (h.field σ x)
  have hb : |k.barEta p β σ x| ≤ γ*W σ :=
    (h.bar σ x).trans (mul_le_of_le_one_right (by positivity) h.u1)
  have hd : |k.damp β σ x| ≤ 2 := by
    rw [abs_of_pos (k.damp_pos _ _ _)]; exact (k.damp_bounds _ _ _).2
  have ht : |tanh (β*k.corrected σ x (x+a))| ≤ 2 * (γ * W σ) := by
    apply (tanh_abs _).trans
    rw [abs_mul]
    refine mul_le_mul h.temp ((h.difference _ _).trans ?_) (abs_nonneg _) (by norm_num)
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.g1]) hw
  rw [bracketRem,abs_of_nonneg hw]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_neg,spin_abs,mul_one,abs_mul]
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add hx (show
    |k.damp β σ x*k.barEta p β σ x| ≤ 2*(γ*W σ) by
      rw [abs_mul]; exact mul_le_mul hd hb (abs_nonneg _) (by norm_num))))
    (mul_le_mul (spin_diff_le σ _ _) ht (abs_nonneg _) (by norm_num))).trans
  exact le_of_eq (by ring)

end Kawasaki.Kac
