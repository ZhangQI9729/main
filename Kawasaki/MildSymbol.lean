import Kawasaki.PositiveGain

/-! Damped smooth symbols on an annulus. Directional differentiation introduces just one time factor. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

variable {P g : Plane → ℝ} {c d γ : ℝ} {L : ℝ} {m : ℕ}
open scoped ComplexConjugate

def damp (P g : Plane → ℝ) (t : ℝ) (x : Plane) := P x * exp (-(g x)*t)

theorem derivative_symbol (hP : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ g)
    (v : Plane) (t : ℝ) :
    directional v (damp P g t) = fun x =>
      damp (directional v P) g t x - t*damp (fun y => P y * directional v g y) g t x := by
  have hp := hP.differentiable (by simp)
  have hq := hg.differentiable (by simp)
  funext x
  have hh := (hp x).hasFDerivAt.mul (((hq x).hasFDerivAt.neg.mul_const t).exp)
  unfold damp directional
  change (fderiv ℝ (P * fun y => exp ((-g) y * t)) x) v = _
  rw [hh.fderiv]
  simp only [Pi.neg_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply,smul_eq_mul]
  ring

theorem forward_linear (v : Plane) (t : ℝ) (m : ℕ) (x : Plane) :
    forward v (fun y => P y - t*g y) m x = forward v P m x - t*forward v g m x := by
  induction m generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [forward,ih]
    ring

theorem gap_directional (hg : Continuous g) (h : ∀ x, P x ≠ 0 → c ≤ g x)
    (v : Plane) : ∀ x, directional v P x ≠ 0 → c ≤ g x := by
  intro x hx
  by_contra! he
  have hh : P =ᶠ[𝓝 x] Function.const Plane 0 := by
    filter_upwards [hg.continuousAt (gt_mem_nhds he)] with y hy
    exact by_contra fun h' => (not_lt.mpr (h y h')) hy
  apply hx
  rw [directional,hh.fderiv_eq,fderiv_const]
  rfl

theorem slack_exp (hab : a < b) :
    t * exp (-b*t) ≤ (b-a)⁻¹ * exp (-a*t) := by
  have h := Real.add_one_le_exp ((b-a)*t)
  have ha : (b-a)*t ≤ exp ((b-a)*t) := by linarith
  rw [le_inv_mul_iff₀ (sub_pos.mpr hab),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ha (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring)

end Kawasaki.Comparison

