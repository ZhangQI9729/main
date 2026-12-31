import Kawasaki.PowerModulus

/-! Parameterize the total energy by an integer power. The loss of
two powers in the modulus estimate will be strictly smaller than the
available gap, including when p = 2. -/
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

def degree (p : ℕ) := 2*p*(p+2)
def exponent (p q : ℕ) := 2*p*q+2
def gain (p : ℕ) : ℝ := ((2*p:ℕ):ℝ)⁻¹

theorem degree_pos (hp : 2 ≤ p) : 0 < degree p := by
  have : 0 < p := by omega
  unfold degree; positivity

theorem gain_pos (hp : 2 ≤ p) : 0 < gain p := by
  have : 0 < p := by omega
  unfold gain; positivity

theorem exponent_lt (hp : 2 ≤ p) (hq : q ≤ p+1) : exponent p q < degree p := by
  unfold exponent degree
  nlinarith

structure PowerCap (y : Grid N → ℝ) (p : ℕ) (L b : ℝ) : Prop where
  hp : 2 ≤ p
  hL : 0 < L
  hb : 1 ≤ b
  mass : momentGrid y (p+2) ≤ b^degree p
  change : ∀ z, momentGrid (deltaGrid z y) p ≤ b^degree p * ‖gridPoint z‖ * L

theorem Shifts.cap (h : Shifts K Q p L) (hQ : 0 < Q) (hp : Even p) (hp' : 2 ≤ p)
    (hL : 0 < L) (y : Grid N → ℝ) :
    ∃ b : ℝ, total K Q p y = b^degree p ∧ PowerCap y p L b := by
  have ht := total_one K hQ hp hp' y
  have hn : 0 < (degree p:ℝ) := by exact_mod_cast degree_pos hp'
  let b := (total K Q p y)^((degree p:ℝ)⁻¹)
  have he : b^degree p = total K Q p y :=
    rpow_inv_natCast_pow (zero_le_one.trans ht) (degree_pos hp').ne'
  refine ⟨b,he.symm,hp',hL,one_le_rpow ht (by positivity),?_,fun z => ?_⟩
  · rw [he,total]
    exact le_add_of_nonneg_left (add_nonneg zero_le_one (diss_nonneg K hQ hp hp' _))
  rw [he]
  have hm : diss K Q p y ≤ total K Q p y := by
    unfold total; linarith [moment_nonneg y (p+2)]
  apply (h _ _).trans
  linarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ L*‖gridPoint z‖)]

namespace PowerCap
variable (h : PowerCap y p L b)
include h

theorem pos : 0 < b := zero_lt_one.trans_le h.hb

theorem moment (hq : q ≤ p+2) : momentGrid y q ≤ 2*b^(2*p*q) := by
  have ht := h.mass
  rw [degree,pow_mul] at ht
  rw [pow_mul]
  exact moment_rescale (pow_pos h.pos _) ht hq

theorem easy (hq : q ≤ p+1) (z : Grid N) :
    momentGrid (deltaGrid z (y^q)) 1 ≤ 4*b^(2*p*q) := by
  simp only [momentGrid,deltaGrid,Pi.pow_apply,pow_one]
  apply (av_mono fun i => abs_sub (y (i+z)^q) (y i^q)).trans
  simp only [abs_pow,av_add]
  rw [av_shift (fun i => |y i|^q)]
  change momentGrid y q + momentGrid y q ≤ _
  linarith [h.moment (show q ≤ p+2 by omega)]

theorem fine (hq : q ≤ p+1) (hq' : 0 < q) {z : Grid N} (hz : z ≠ 0) :
    momentGrid (deltaGrid z (y^q)) 1 ≤
      ((q:ℝ)*(3+L))*b^(2*p*q+4)*(‖gridPoint z‖^gain p)^2 := by
  have ht := h.mass
  rw [degree,pow_mul] at ht
  have hb := h.pos
  have hz' := gridPoint_pos hz
  let v := b^(2*(p+2))*(‖gridPoint z‖^gain p)^2
  have hv : 0 < v := by unfold v; positivity
  have he : v^p = b^degree p * ‖gridPoint z‖ := by
    have hp : 0 < p := by have := h.hp; omega
    unfold v gain
    rw [mul_pow,← pow_mul,← pow_mul,rpow_inv_natCast_pow hz'.le (by positivity),
      show 2*(p+2)*p = degree p by unfold degree; ring]
  apply (power_l1 (pow_pos hb _) hv h.hp hq z ht (by rw [he]; exact h.change z)).trans
  unfold v
  rw [← pow_mul,show 2*p*q+4 = 2*p*(q-1)+2*(p+2) by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq'.ne'
    rw [Nat.succ_sub_one,Nat.succ_eq_add_one]; ring, pow_add]
  exact le_of_eq (by ring)

end PowerCap
end Kawasaki.Auxiliary
