import Kawasaki.PowerCap

/-! The strict exponent slack in e:mixed and the correction for
the constant mode. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
variable {u v b L : ℝ}

def modulusCost (p : ℕ) (L : ℝ) := 4 + ((p:ℝ)+1)*(3+L)

theorem modulusCost_pos (p : ℕ) (hL : 0 < L) : 0 < modulusCost p L := by
  unfold modulusCost; positivity

namespace PowerCap
variable (h : PowerCap y p L b)
include h

theorem interpolate (hq : q ≤ p+1) {z : Grid N} (hz : z ≠ 0) :
    momentGrid (deltaGrid z (y^q)) 1 ≤
      ‖gridPoint z‖^gain p * (modulusCost p L * b^exponent p q) := by
  have hb := h.pos
  have hL := h.hL
  have hc := modulusCost_pos p hL
  by_cases hq' : q = 0
  · subst q
    simp only [momentGrid,deltaGrid,pow_zero,Pi.one_apply,sub_self,abs_zero,pow_one,av_const]
    positivity
  let X := momentGrid (deltaGrid z (y^q)) 1
  have h1 : X ≤ modulusCost p L * b^(2*p*q) :=
    (h.easy hq z).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  have h2 : X ≤ modulusCost p L * b^(2*p*q+4)*(‖gridPoint z‖^gain p)^2 := by
    apply (h.fine hq (Nat.pos_of_ne_zero hq') hz).trans
    gcongr
    unfold modulusCost
    exact le_add_of_nonneg_of_le (by norm_num) (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hq) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq]
  apply (mul_le_mul h1 h2 (moment_nonneg _ _) (by positivity)).trans
  rw [exponent,pow_add,pow_add]
  exact le_of_eq (by ring)

theorem modulus (hq : q ≤ p+1) :
    gridModulus (gain p) (cx (y^q)) ≤ modulusCost p L * b^exponent p q := by
  have hb := h.pos
  have hc := modulusCost_pos p h.hL
  apply sup'_le
  intro z _
  by_cases hz : z = 0
  · rw [hz,gridShift_zero,sub_self]
    simp only [gridL1,Pi.zero_apply,norm_zero,sum_const_zero,mul_zero]
    positivity
  have he : gridL1 (gridShift z (cx (y^q)) - cx (y^q)) =
      momentGrid (deltaGrid z (y^q)) 1 := by
    simp only [gridL1,gridShift,cx,Pi.sub_apply,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,momentGrid,av,deltaGrid,pow_one]
  rw [he,Real.rpow_neg (norm_nonneg _),inv_mul_le_iff₀ (by have := gridPoint_pos hz; positivity)]
  exact h.interpolate hq hz

theorem size (hq : q ≤ p+1) :
    gridL1 (cx (y^q)) + gridModulus (gain p) (cx (y^q)) ≤
      (2 + modulusCost p L)*b^exponent p q := by
  rw [add_mul]
  apply add_le_add _ (h.modulus hq)
  have he : gridL1 (cx (y^q)) = momentGrid y q := by
    simp only [gridL1,cx,Pi.pow_apply,Complex.norm_real,Real.norm_eq_abs,abs_pow,momentGrid,av]
  rw [he]
  exact (h.moment (by omega)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h.hb (Nat.le_add_right _ 2)) (by norm_num))

end PowerCap

def Mixed (ρ : Plane → ℝ) (p : ℕ) (L A : ℝ) :=
  ∀ N, 16 ≤ N → ∀ (y : Grid N → ℝ) (b : ℝ), PowerCap y p L b →
    ∀ q, q ≤ p+1 → ∀ z : Grid N → ℝ,
      |av (fun i => (y^q) i * z i)| ≤ A * gn ρ (-(gain p/2)) z * b^exponent p q

theorem mixed_bound (H : Cutoff ρ) (hp : 2 ≤ p) (hL : 0 < L) :
    ∃ A, 0 < A ∧ Mixed ρ p L A := by
  obtain ⟨A,hA,he⟩ := H.grid_duality (gain_pos hp) (half_lt_self (gain_pos hp))
  have hc := modulusCost_pos p hL
  refine ⟨A*(2+modulusCost p L),by positivity,fun N hN y b h q hq z => ?_⟩
  have ht := he N hN (cx (y^q)) (cx z)
  have hu : gridDual (cx (y^q)) (cx z) = (av (fun i => (y^q) i*z i):ℂ) :=
    gridDual_real _ _
  rw [hu,Complex.norm_real,Real.norm_eq_abs] at ht
  exact (ht.trans (mul_le_mul_of_nonneg_left (h.size hq)
    (mul_nonneg hA.le (gridNorm_nonneg _ _ _)))).trans_eq (by unfold gn; ring)

end Kawasaki.Auxiliary
