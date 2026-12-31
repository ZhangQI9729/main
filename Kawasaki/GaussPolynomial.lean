import Kawasaki.RowMoments
import Kawasaki.GaussianRecurrence

/-! The scalar Gaussian moment as a polynomial in the variance. -/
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
open ProbabilityTheory

def normalPower : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, _ => 0
  | p+2, v => (p+1:ℝ)*v*normalPower p v

theorem normalPower_zero (p : ℕ) : normalPower p 0 = 0^p := by
  match p with
  | 0 => simp [normalPower]
  | 1 => simp [normalPower]
  | p+2 => simp [normalPower]

theorem normalPower_cont (p : ℕ) : Continuous (normalPower p) := by
  induction p using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_const
  | more p ih _ =>
    simp only [show normalPower (p+2) = fun v => (p+1:ℝ)*v*normalPower p v by
      funext; rw [normalPower]]
    fun_prop

theorem normalPower_deriv (p : ℕ) (v : ℝ) :
    HasDerivAt (normalPower (p+2)) (pairs p*normalPower p v) v := by
  induction p using Nat.twoStepInduction with
  | zero =>
    simpa [pairs,normalPower] using (show HasDerivAt (fun t => (0+1:ℝ)*t*1) 1 v by
      simpa using hasDerivAt_id' v)
  | one =>
    have he : normalPower 3 = fun _ => 0 := by funext; simp [normalPower]
    rw [he,normalPower,mul_zero]; exact hasDerivAt_const _ _
  | more p ih _ =>
    have hd := (((hasDerivAt_id' v).const_mul ((p+2:ℝ)+1)).mul ih)
    convert hd using 1
    · funext x
      rw [normalPower]
      push_cast
      rfl
    · rw [normalPower]
      unfold pairs
      push_cast
      ring

theorem normalPower_moment {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {V : ℝ}
    (h : MeasurePreserving X μ (Quadratic.law V)) (hv : 0 ≤ V) (p : ℕ) :
    (∫ w, X w^p ∂μ) = normalPower p V := by
  induction p using Nat.twoStepInduction with
  | zero => simp [normalPower]
  | one =>
    simp only [pow_one,normalPower]
    exact (integral_map h.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => x) (μ.map X) from
        measurable_id.aestronglyMeasurable)).symm.trans (by
          rw [h.map_eq,Quadratic.law,integral_id_gaussianReal])
  | more p ih _ => rw [gauss_pair h hv,ih,normalPower]

end Kawasaki.Auxiliary
