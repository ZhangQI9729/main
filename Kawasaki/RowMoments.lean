import Kawasaki.JumpTaylor

/-! A stationary recursion for the derivative of a directional moment.
The second-order coefficient is the exact spectral energy. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}
variable {B D r : ℝ}

def rowMoment (P : Measure (State N)) (K : Kac (Grid N)) (δ : ℝ) (p : ℕ)
    (u : Grid N → ℝ) := moment P K δ (fun x => x^p) u

theorem zero_row (P : Measure (State N)) [IsProbabilityMeasure P] (K : Kac (Grid N))
    (δ : ℝ) (p : ℕ) : rowMoment P K δ p 0 = 0^p := by
  simp [rowMoment,moment,project_zero]

def recursionCost (B D r : ℝ) (p : ℕ) := jumpTaylorCost B p * roughCost D r B (p+2)

theorem recursionCost_pos (hB : 0 < B) (hD : 0 < D) (r : ℝ) (p : ℕ) :
    0 < recursionCost B D r p := mul_pos (jumpTaylorCost_pos hB p) (roughCost_pos hD hB _ _)

variable (a : Critical K β Q δ m c B D r C) (h : Rough K β Q δ m B D r P)
include a h

theorem Rough.first_deriv (hu : u ∈ ball N) :
    HasDerivAt (fun t => rowMoment P K δ 1 (direction u (relax K Q 1 u) t)) 0 0 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^1) 1 x := by simpa using hasDerivAt_id' x
  have he := h.moment_deriv (by fun_prop) continuous_const hd u (relax K Q 1 u)
  rw [h.derivative_eq (by linarith [a.sector]) hu.1 (by fun_prop) continuous_const hd] at he
  simpa only [rowMoment,correction,pow_one,add_sub_cancel_left,_root_.one_mul,sub_self,mul_zero,
    sum_const_zero,integral_zero,neg_zero] using he

theorem Rough.recursion (hu : u ∈ ball N) (p : ℕ) :
    ∃ v, HasDerivAt (fun t => rowMoment P K δ (p+2) (direction u (relax K Q 1 u) t)) v 0 ∧
      |v + 2*pairs p*energy (K.apply u)*rowMoment P K δ p u| ≤
        recursionCost B D r p * δ * width N^(p+2) * rowWeight K u := by
  let d (x : ℝ) := (p+2:ℝ)*x^(p+1)
  let f (x : ℝ) := x^(p+2)
  have hf : ContDiff ℝ 1 f := by unfold f; fun_prop
  have hd : Continuous d := by unfold d; fun_prop
  have he (x : ℝ) : HasDerivAt f (d x) x := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,show p+2-1 = p+1 by omega] using
      hasDerivAt_pow (p+2) x
  have hs := h.moment_deriv hf.continuous hd he u (relax K Q 1 u)
  rw [h.derivative_eq (by linarith [a.sector]) hu.1 hf hd he] at hs
  refine ⟨_,hs,?_⟩
  let A := jumpTaylorCost B p*δ*rowWeight K u
  have hA : 0 ≤ A := mul_nonneg (mul_pos (jumpTaylorCost_pos a.hB p) a.hd).le
    (weight_nonneg K u)
  have hj := h.int (correction_cont K β Q δ (loading K δ u) u hf.continuous hd)
  have hk := (h.int ((project_cont K δ u).pow p)).const_mul (2*pairs p*energy (K.apply u))
  have hl := (h.int ((cont_rough K δ).pow (p+2))).const_mul A
  rw [neg_add_eq_sub,abs_sub_comm,rowMoment,moment,← integral_const_mul,← integral_sub hj hk]
  apply (abs_integral_le_integral_abs).trans
  apply (integral_mono_ae (hj.sub hk).abs hl (h.sector.mono fun _ hw =>
    a.jump_taylor hw hu p)).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (h.estimate _) hA).trans
  exact le_of_eq (by unfold A recursionCost; ring)

end Kawasaki.Auxiliary
