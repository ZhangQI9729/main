import Kawasaki.EnergyDyadicRefine

/-! Measurability, support, and energy of adapted step processes. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {T σ R K L t s a u : ℝ} {p q : Phase} {i : RealMode}
    {l h m : Window T} {w v : Noise T} {Q : Measure (Noise T)}
    {b b₁ b₂ : Noise T → ℝ → Phase} {S S₁ S₂ : Noise T → ℝ}
    {U U₁ U₂ : Noise T → Noise T} {j n k : ℕ}


namespace DyadicIto
variable (g : DyadicIto Q σ R n l h b S)
include g

theorem meas : Measurable S := by
  induction g with
  | step _ d => exact d.itoSum_meas _ _
  | join _ _ ha hb => exact ha.add hb

theorem control_meas : Measurable (Function.uncurry b) := by
  induction g with
  | @step l h hl d =>
    have hm : MeasurableSet {u : Noise T × ℝ | u.2 ∈ Ioc l.val h.val} :=
      measurable_snd measurableSet_Ioc
    have he : Function.uncurry (fun w => rectangle l h (d.value w)) =
        {u : Noise T × ℝ | u.2 ∈ Ioc l.val h.val}.indicator (d.value ∘ Prod.fst) := by
      funext u
      by_cases hs : u.2 ∈ Ioc l.val h.val <;>
        simp only [Function.uncurry,rectangle,indicator,mem_setOf_eq,hs,Function.comp_apply]
    rw [he]
    exact (d.value_meas.comp measurable_fst).indicator hm
  | join _ _ ha hb => exact ha.add hb

theorem value_meas (s : ℝ) : Measurable (fun w => b w s) :=
  g.control_meas.comp (measurable_id.prodMk measurable_const)

theorem lp (w : Noise T) : MemLp (b w) 2 (timeLaw T) := by
  induction g with
  | step => exact rect_lp _ _ _
  | join _ _ ha hb => exact ha.add hb

theorem outside (w : Noise T) (hs : s ∉ Ioc l.val h.val) : b w s = 0 := by
  induction g with
  | step => exact indicator_of_notMem hs _
  | join ga gb ha hb =>
    rw [Pi.add_apply,Pi.add_apply,ha (fun e => hs ⟨e.1,e.2.trans gb.bounds⟩),
      hb (fun e => hs ⟨lt_of_le_of_lt ga.bounds e.1,e.2⟩),zero_add]

theorem bound (w : Noise T) (s : ℝ) : ‖b w s‖ ≤ R := by
  induction g with
  | @step l h hl d =>
    change ‖rectangle l h (d.value w) s‖ ≤ R
    by_cases hs : s ∈ Ioc l.val h.val
    · rw [rectangle,indicator_of_mem hs]
      exact d.bound _
    rw [rectangle,indicator_of_notMem hs,norm_zero]
    exact (norm_nonneg (d.coeff 0)).trans (d.bound _)
  | @join l h _ _ _ _ _ ga gb ha hb =>
    simp only [Pi.add_apply]
    rcases le_total s (halfTime l h).val with ht|ht
    · rwa [gb.outside w (fun e => ht.not_gt e.1),add_zero]
    rcases ht.eq_or_lt with he|he
    · rwa [gb.outside w (fun e => he.symm.le.not_gt e.1),add_zero]
    rwa [ga.outside w (fun e => he.not_ge e.2),zero_add]

theorem action_bound (w : Noise T) : action T (b w) ≤ T*R^2 :=
  action_le (l.property.1.trans l.property.2) (g.lp w) (fun _ _ => g.bound w _)

end DyadicIto

end Kawasaki.Energy

