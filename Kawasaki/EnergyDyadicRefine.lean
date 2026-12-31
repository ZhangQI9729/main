import Kawasaki.EnergyDyadicIto

/-! Common refinement and subtraction of predictable stochastic sums. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {T σ R K L t s a u : ℝ} {p q : Phase} {i : RealMode}
    {l h m : Window T} {w v : Noise T} {Q : Measure (Noise T)}
    {b b₁ b₂ : Noise T → ℝ → Phase} {S S₁ S₂ : Noise T → ℝ}
    {U U₁ U₂ : Noise T → Noise T} {j n k : ℕ}


theorem Decision.itoSum_sub (d : Decision Q l R) (e : Decision Q l K) (σ : ℝ) (h : Window T) :
    (d.difference e).itoSum σ h = d.itoSum σ h - e.itoSum σ h := by
  funext w
  rw [Pi.sub_apply,itoSum,itoSum,itoSum,difference_value,
    score_sub (d.value_sparse _) (e.value_sparse _)]
  ring

theorem Decision.rectangle_sub (d : Decision Q l R) (e : Decision Q l K) (h : Window T) :
    (fun w => rectangle l h ((d.difference e).value w)) =
      (fun w => rectangle l h (d.value w)) - (fun w => rectangle l h (e.value w)) := by
  funext w
  rw [Pi.sub_apply,difference_value,rectangle,rectangle,rectangle,indicator_sub]
  rfl

namespace DyadicIto

theorem bounds (g : DyadicIto Q σ R n l h b S) : l ≤ h := by
  induction g with
  | step hl => exact hl
  | join _ _ ha hb => exact ha.trans hb

theorem refine_once (g : DyadicIto Q σ R n l h b S) : DyadicIto Q σ R (n+1) l h b S := by
  induction g with
  | @step l h hl d =>
    obtain ⟨ha,hb⟩ := halfTime_bounds hl
    have he : (fun w => rectangle l h (d.value w)) =
        (fun w => rectangle l (halfTime l h) (d.value w)) +
        (fun w => rectangle (halfTime l h) h ((d.delay ha).value w)) :=
      funext fun _ => rect_split _ ha hb
    rw [he,d.itoSum_split ha]
    exact join (step ha d) (step hb (d.delay ha))
  | join _ _ ha hb => exact join ha hb

theorem refine_to (g : DyadicIto Q σ R n l h b S) (hk : n ≤ k) :
    DyadicIto Q σ R k l h b S := by
  induction hk with
  | refl => exact g
  | step _ ih => exact ih.refine_once

theorem sub_same (g : DyadicIto Q σ R n l h b₁ S₁) (g' : DyadicIto Q σ K n l h b₂ S₂) :
    DyadicIto Q σ (R+K) n l h (b₁-b₂) (S₁-S₂) := by
  induction g generalizing b₂ S₂ with
  | step hl d =>
    cases g' with
    | step _ e =>
      rw [← d.rectangle_sub e,← d.itoSum_sub e]
      exact step hl _
  | join _ _ ha hb =>
    cases g' with
    | join ha' hb' =>
      rw [add_sub_add_comm,add_sub_add_comm]
      exact join (ha ha') (hb hb')

theorem sub (g : DyadicIto Q σ R n l h b₁ S₁) (g' : DyadicIto Q σ K k l h b₂ S₂) :
    DyadicIto Q σ (R+K) (max n k) l h (b₁-b₂) (S₁-S₂) :=
  (g.refine_to (le_max_left _ _)).sub_same (g'.refine_to (le_max_right _ _))

end DyadicIto

end Kawasaki.Energy

