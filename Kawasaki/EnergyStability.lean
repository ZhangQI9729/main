import Kawasaki.EnergyAnchor

/-! Pathwise stability at a common driving noise with arbitrary L² drift shifts. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}
  {b c e : ℝ → Phase} {k j r : ℝ → ℝ}
variable {L : ℝ}

namespace Anchor
variable (h : Anchor C ν A χ M D T φ z v K)
include h

theorem compare (hx : Driven ν A χ M D T φ z v x f b L)
    (hy : Driven ν A χ M D T φ z v y g c L)
    (hk : Integrable k (timeLaw T)) (hp : ∀ s, 0 ≤ k s)
    (he : MemLp (offset k (b-c) x y) 2 (timeLaw T)) :
    Estimate ν χ T φ x y k (result (pairCost C ν χ K L) T k (offset k (b-c) x y) x y) := by
  apply h.dual.estimate h.ht h.hn h.hc h.seq hx.path hy.path h.ref
    (hx.drive.subtract hy.drive hx.lp hy.lp) (hx.lp.sub hy.lp) hk hp he
  filter_upwards [h.cap,h.grad_bound hx,h.grad_bound hy] with n hn hf hg
  let F s := gradient (φ n) (x s-z s)
  let G s := gradient (φ n) (y s-z s)
  let r s := 4*(F s+G s)
  have hu : Continuous F := (gradient_cont H _).comp (hx.path.cont.sub h.ref.cont)
  have hv : Continuous G := (gradient_cont H _).comp (hy.path.cont.sub h.ref.cont)
  have hr : Continuous r := continuous_const.mul (hu.add hv)
  refine ⟨r,hr,fun _ => mul_nonneg (by norm_num) (add_nonneg (gradient_nn _ _)
    (gradient_nn _ _)),fun _ => Or.inr le_rfl,?_⟩
  rw [amp_accum _ _ _ _ _ _ h.ref.cont hr,pairCost]
  apply add_le_add hn (mul_le_mul_of_nonneg_left _ (multCost_nn _ _ h.hn))
  have hh : accum r T = 4*(accum F T+accum G T) := by
    unfold accum r; rw [integral_const_mul,integral_add (time_int hu T) (time_int hv T)]
  rw [hh]
  change accum F T ≤ _ at hf
  change accum G T ≤ _ at hg
  linarith

theorem stability (hx : Driven ν A χ M D T φ z v x f b L)
    (hy : Driven ν A χ M D T φ z v y g c L) :
    Estimate ν χ T φ x y 0
      (exp (pairCost C ν χ K L) * (‖loc (x 0)-loc (y 0)‖^2 + action T (b-c))) := by
  have he := h.compare hx hy (k := 0) (integrable_const _) (fun _ => le_rfl)
    (by rw [offset_zero]; exact hx.lp.sub hy.lp)
  rwa [result,offset_zero,tilt_zero,one_mul,loc_sub] at he

end Anchor
end Kawasaki.Energy

