import Kawasaki.PathBounded
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A time change bounded in displacement and logarithmic distortion, in both directions. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T r s : ℝ} {E : Type} [MetricSpace E]

structure Control (e : Window T ≃o Window T) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  move : ∀ x, dist x (e x) ≤ r
  upper : ∀ x y, dist (e x) (e y) ≤ Real.exp r * dist x y
  lower : ∀ x y, dist x y ≤ Real.exp r * dist (e x) (e y)

variable {e f : Window T ≃o Window T}

theorem Control.id (T : ℝ) : Control (OrderIso.refl (Window T)) 0 := by
  constructor <;> simp

theorem Control.mono (h : Control e r) (hrs : r ≤ s) : Control e s :=
  ⟨h.nonneg.trans hrs,fun t => (h.move t).trans hrs,fun x y => (h.upper x y).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hrs) dist_nonneg),
    fun x y => (h.lower x y).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hrs) dist_nonneg)⟩

theorem Control.symm (h : Control e r) : Control e.symm r := by
  refine ⟨h.nonneg,fun t => ?_,fun x y => ?_,fun x y => ?_⟩
  · simpa only [OrderIso.apply_symm_apply,dist_comm (e.symm t)] using h.move (e.symm t)
  · simpa only [OrderIso.apply_symm_apply] using h.lower (e.symm x) (e.symm y)
  simpa only [OrderIso.apply_symm_apply] using h.upper (e.symm x) (e.symm y)

theorem Control.trans (h : Control e r) (g : Control f s) : Control (e.trans f) (r+s) := by
  refine ⟨add_nonneg h.nonneg g.nonneg,fun t => ?_,fun x y => ?_,fun x y => ?_⟩
  · exact (dist_triangle t (e t) (f (e t))).trans (add_le_add (h.move t) (g.move (e t)))
  · rw [add_comm,Real.exp_add,mul_assoc]
    exact (g.upper (e x) (e y)).trans (mul_le_mul_of_nonneg_left (h.upper x y)
      (Real.exp_pos s).le)
  rw [Real.exp_add,mul_assoc]
  exact (h.lower x y).trans (mul_le_mul_of_nonneg_left (g.lower (e x) (e y))
    (Real.exp_pos r).le)

end Kawasaki.DPath

