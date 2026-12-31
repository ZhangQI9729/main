import Kawasaki.PowerDifference

/-! Transfer spatial differences to block powers using the exact
grid stencil. The last block uses the same cancellation. -/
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

theorem av_sum {ι : Type} (a : Finset ι) (F : ι → Grid N → ℝ) :
    av (fun x => ∑ i ∈ a, F i x) = ∑ i ∈ a, av (F i) := by
  simp only [av,← mul_sum]
  rw [sum_comm]

theorem grid_sum_power (hp : 0 < p) {a : Grid N → ℂ} (ha : ∑ z, ‖a z‖ ≤ L)
    (F : Grid N → Grid N → ℝ) :
    gridL2Sq (fun x => ∑ z, a z * (F z x:ℂ)) ^ p ≤
      L^(2*p-1) * ∑ z, ‖a z‖ * momentGrid (F z) (2*p) := by
  apply (av_pow p (f := fun x => ‖∑ z, a z * (F z x:ℂ)‖^2) (fun _ => sq_nonneg _)).trans
  have he (x : Grid N) :
      (‖∑ z, a z * (F z x:ℂ)‖^2)^p ≤ L^(2*p-1) * ∑ z, ‖a z‖ * |F z x|^(2*p) := by
    rw [← pow_mul]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact weighted_powers (by positivity) (fun _ _ => norm_nonneg _) (fun _ _ => abs_nonneg _) ha
  apply (av_mono he).trans
  rw [av_mul,av_sum]
  simp only [av_mul,momentGrid,le_refl]

theorem stencil_basic (hp : 0 < p) {a : Frequency → ℝ} (ha : stencilMoment N a 0 ≤ L)
    (f : Grid N → ℝ) :
    gridL2Sq (gridOp a (cx f))^p ≤ L^(2*p-1)*L*momentGrid f (2*p) := by
  rw [stencil_mass] at ha
  rw [gridOp_conv,show convGrid _ (cx f) = _ from funext (convGrid_left (stencil N a) (cx f))]
  apply (grid_sum_power hp ha (fun z x => f (x + -z))).trans
  have he (z : Grid N) : momentGrid (fun x => f (x + -z)) (2*p) = momentGrid f (2*p) :=
    av_shift (fun x => |f x|^(2*p)) (-z)
  have ht := (sum_nonneg (fun z _ => norm_nonneg (stencil N a z))).trans ha
  simp only [he,← sum_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity))
    (moment_nonneg _ _)

theorem stencil_diff (hp : 0 < p) {a : Frequency → ℝ} (ha : stencilMoment N a 0 ≤ L)
    (hz : ∑ z, stencil N a z = 0)
    (hf : ∀ v, momentGrid (deltaGrid v f) (2*p) ≤ ‖gridPoint v‖^s * B) :
    gridL2Sq (gridOp a (cx f))^p ≤ L^(2*p-1)*stencilMoment N a s*B := by
  rw [stencil_mass] at ha
  have ht := (sum_nonneg (fun z _ => norm_nonneg (stencil N a z))).trans ha
  have he : gridOp a (cx f) = fun x => ∑ z, stencil N a z * (deltaGrid (-z) f x:ℂ) := by
    funext x
    rw [gridOp_conv,convGrid_left]
    simp only [cx,gridShift,deltaGrid,Complex.ofReal_sub,mul_sub,sum_sub_distrib,← sum_mul,
      hz,zero_mul,sub_zero]
  rw [he]
  apply (grid_sum_power hp ha (fun z => deltaGrid (-z) f)).trans
  rw [mul_assoc,stencilMoment,sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun z _ => ?_
  rw [mul_assoc,← norm_neg (gridPoint z),← gridPoint_neg]
  exact mul_le_mul_of_nonneg_left (hf (-z)) (norm_nonneg _)

end Kawasaki.Auxiliary
