import Kawasaki.PolynomialComparison
import Kawasaki.WindowCosts

/-! Uniform bounds on the sums of absolute coefficients in the
polynomials representing arbitrary continuous blocks of grid extensions. -/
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
variable {ρ : Plane → ℝ} {ψ φ : Frequency → ℝ} {J : ℝ} {L n l : ℕ} {q : ℕ} {v₀ : Torus} {z₀ : ℂ}

def signRow (u : Grid N → ℝ) (i : Grid N) : ℝ := if 0 ≤ u i then 1 else -1

theorem signRow_abs (u : Grid N → ℝ) (i : Grid N) : |signRow u i| = 1 := by
  unfold signRow; split <;> simp

theorem mass_sign (u : Grid N → ℝ) : mass u = evaluate u (signRow u) := by
  apply sum_congr rfl
  intro i _
  unfold signRow
  split
  · next h => rw [abs_of_nonneg h,mul_one]
  · next h => rw [abs_of_neg (lt_of_not_ge h)]; ring

theorem extension_sign (u : Grid N → ℝ) :
    ‖extension (fun x => (signRow u x : ℂ))‖ ≤ 16*width N^2 := by
  apply (extension_log zero_le_one (fun x => by
    rw [Complex.norm_real,norm_eq_abs,signRow_abs])).trans
  have hn : 1 ≤ 2*(N:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  rw [width,mesh,log_inv,abs_neg,abs_of_nonneg (log_nonneg hn)]
  exact le_of_eq (by ring)

theorem row_price (H : Cutoff ρ) (hz : ‖z₀‖ ≤ 1) (v₀ : Torus) (j : ℕ) :
    mass (Chaos.row N ρ j z₀ v₀) ≤ 32*H.smoothC*width N^2 := by
  let u := Chaos.row N ρ j z₀ v₀
  rw [mass_sign,row_eval H]
  apply (le_abs_self _).trans
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hz).trans
  apply (ContinuousMap.norm_coe_le_norm _ _).trans
  apply (H.block_bound _ _).trans
  exact (mul_le_mul_of_nonneg_left (extension_sign u)
    (mul_nonneg (by norm_num) H.smoothC_pos.le)).trans_eq (by ring)

def cutRow (ρ : Plane → ℝ) (J : ℝ) (x y : Grid N) := (stencil N (cutSymbol ρ J) (x-y)).re

theorem cutRow_apply (ρ : Plane → ℝ) (J : ℝ) (x : Grid N) :
    (fun f => gridCut ρ J f x) = evaluate (cutRow ρ J x) := by
  funext f
  rw [gridCut,gridOp_conv]
  simp [cutRow,evaluate,Complex.re_sum,convGrid]

theorem cut_price (H : Cutoff ρ) (hJ : 1 ≤ J) (x : Grid N) :
    mass (cutRow ρ J x) ≤ 16*H.smoothC*width N^2 := by
  have hj : 0 < J := zero_lt_one.trans_le hJ
  let u := cutRow ρ J x
  let f := fun i => (signRow u i:ℂ)
  rw [mass_sign,← cutRow_apply]
  apply (le_abs_self _).trans
  rw [← norm_eq_abs,← Complex.norm_real,H.gridCut_eq hj]
  apply (ContinuousMap.norm_coe_le_norm _ _).trans
  apply (H.lowPass_norm hj (extension f)).trans
  exact (mul_le_mul ((Classical.choose_spec H.kernel_L1).2 _ hJ)
    (extension_sign u) (norm_nonneg _) H.smoothC_pos.le).trans_eq (by unfold Cutoff.smoothC; ring)

end Kawasaki.Auxiliary

