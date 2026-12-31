import Kawasaki.EnergyDyadicIsometry

/-! Bounded predictable controls, including a stopped continuous adapted process. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {T σ R K L t s a u : ℝ} {p q : Phase} {i : RealMode}
    {l h m : Window T} {w v : Noise T} {Q : Measure (Noise T)}
    {b b₁ b₂ : Noise T → ℝ → Phase} {S S₁ S₂ : Noise T → ℝ}
    {U U₁ U₂ : Noise T → Noise T} {j n k : ℕ}

variable {ht : 0 ≤ T} {B : Noise T → ℝ → Phase}
    {f : ℕ → Noise T → ℝ → Phase} {V : ℕ → Noise T → ℝ} {Y : ℕ → Noise T → Noise T}


structure PredictableControl (Q : Measure (Noise T)) (R : ℝ) (B : Noise T → ℝ → Phase) : Prop where
  meas : Measurable (Function.uncurry B)
  past : ∀ l : Window T, Past Q l (fun w => B w l.val)
  bound : ∀ w t, ‖B w t‖ ≤ R
  left : ∀ w, ∀ᵐ t ∂timeLaw T, ContinuousWithinAt (B w) (Iic t) t

namespace PredictableControl
variable (g : PredictableControl Q R B)
include g

theorem section_meas (w : Noise T) : Measurable (B w) :=
  g.meas.comp (measurable_const.prodMk measurable_id)

theorem eval_meas (t : ℝ) : Measurable (fun w => B w t) :=
  g.meas.comp (measurable_id.prodMk measurable_const)

theorem lp (w : Noise T) : MemLp (B w) 2 (timeLaw T) :=
  MemLp.of_bound (g.section_meas w).aestronglyMeasurable R (ae_of_all _ (g.bound w))

theorem energy (ht : 0 ≤ T) (w : Noise T) : action T (B w) ≤ T*R^2 :=
  action_le ht (g.lp w) fun _ _ => g.bound _ _

theorem approximate (hR : 0 < R) (σ : ℝ) (n k : ℕ) (hl : l ≤ h) :
    ∃ b S, DyadicIto Q σ R n l h b S ∧
      ∀ w t, t ∈ Ioc l.val h.val → ∃ s ∈ Icc l.val t, t-s ≤ (h.val-l.val)*(1/2)^n ∧
        ‖b w t - B w s‖ ≤ 2*mesh k := by
  induction n generalizing l h with
  | zero =>
    let d := choosePulse hR k _ (g.eval_meas l) (g.past l)
    refine ⟨_,_,DyadicIto.step hl d,fun w t ht => ⟨l,⟨le_rfl,ht.1.le⟩,?_,?_⟩⟩
    · simpa using sub_le_sub_right ht.2 l.val
    have he := chosen_error hR k _ (g.eval_meas l) (g.past l) w
    rw [clip_eq hR (g.bound w l)] at he
    change ‖rectangle l h (d.value w) t - B w l‖ ≤ _
    rw [rectangle,indicator_of_mem ht]
    exact he
  | succ n ih =>
    obtain ⟨ha,hb⟩ := halfTime_bounds hl
    obtain ⟨b₁,S₁,d₁,e₁⟩ := ih ha
    obtain ⟨b₂,S₂,d₂,e₂⟩ := ih hb
    refine ⟨_,_,DyadicIto.join d₁ d₂,fun w t ht => ?_⟩
    rcases le_or_gt t (halfTime l h).val with he|he
    · obtain ⟨s,hs,hs',hm⟩ := e₁ w t ⟨ht.1,he⟩
      refine ⟨s,hs,hs'.trans_eq ?_,?_⟩
      · simp only [halfTime,pow_succ]; ring
      rw [Pi.add_apply,Pi.add_apply,d₂.outside w (fun h => he.not_gt h.1),add_zero]
      exact hm
    obtain ⟨s,hs,hs',hm⟩ := e₂ w t ⟨he,ht.2⟩
    refine ⟨s,⟨le_trans ha hs.1,hs.2⟩,hs'.trans_eq ?_,?_⟩
    · simp only [halfTime,pow_succ]; ring
    rw [Pi.add_apply,Pi.add_apply,d₁.outside w (fun h => he.not_ge h.2),zero_add]
    exact hm

end PredictableControl

end Kawasaki.Energy

