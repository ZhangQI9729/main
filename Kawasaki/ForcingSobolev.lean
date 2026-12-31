import Kawasaki.MixedSobolev

/-! e:forcing5 for the actual projected force. -/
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
namespace Ensemble
variable (S : Ensemble)

theorem forcing_sob (H : Cutoff ρ) (hp : 0 < p) (hs : 0 < s) (hs' : s ≤ 1)
    (hg : 2*s < gain (2*p)) : S.SobOrder (-s) p S.forcing := by
  have hy : S.SobOrder (-s) p S.Y := by simpa using S.y_sob H hp hs hs' hg 1
  have hx := hy.add (S.z_sob H hp hs hs' hg (by decide : 1 ≤ 3))
  have hc := (((S.y_sob H hp hs hs' hg 3).add
    ((S.mixed_sob H hp hs hs' hg 2 (by decide : 1 ≤ 3)).scale 3)).add
    ((S.mixed_sob H hp hs hs' hg 1 (by decide : 2 ≤ 3)).scale 3)).add
    (S.z_sob H hp hs hs' hg (by decide : 3 ≤ 3))
  apply (((hx.scale S.r).sub (hc.scale (S.D/3))).add (S.remainder_sob hp hs)).center
  filter_upwards [S.scales,S.laws] with n a h
  filter_upwards [h.sector] with w hw
  refine ⟨force_center _ _ _ _ _ (by linarith [a.spin hw]),
    S.Q n/S.δ n*(S.K n).chemical (S.β n) w.1,fun i => ?_⟩
  simp only [forcing,errField,residual,polynomialForce,translated_eq (S.K n) (S.δ n) hw,
    Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Pi.mul_apply,H_cubic_shift,shiftedW,wick,H_one,
    pow_one,Zm,Y]
  ring

theorem forcing_bound (H : Cutoff ρ) (hp : 0 < p) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1/4 ∧ S.SobOrder (-s) p S.forcing := by
  have hg := gain_pos (show 2 ≤ 2*p by omega)
  let s := min (1/4) (gain (2*p)/4)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1/4 := min_le_left _ _
  have hv : s ≤ gain (2*p)/4 := min_le_right _ _
  exact ⟨s,hs,hs',S.forcing_sob H hp hs (by linarith) (by linarith)⟩

end Ensemble
end Kawasaki.Auxiliary
