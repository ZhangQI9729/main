import Kawasaki.SpinMark

/-! The stochastic integral of a predictable vector against the spin
martingale. The displayed pathwise formula is the finite-variation
Stieltjes integral, with the continuous drift and the jump sum explicit. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.Kac
open JumpSystem
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] {β Q a C : ℝ}
    {k : Kac I} {hQ : 0 ≤ Q} {ℓ : (k.auxSystem β hQ).Schedule}
    {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → Config I}
    (h : Chain ℓ μ X)

def spinIntegral (u : Marked Ω I) (a t : ℝ) (w : Ω) :=
  (h.regular w).jumpSum a t (fun r =>
    spinLinear (u r w) (X r w) - spinLinear (u r w) (h.leftState r w)) -
  ∫ r in Set.Ioc a t, (k.auxSystem β hQ).L (spinLinear (u r w)) (h.leftState r w)

theorem spinIntegral_eq (u : Marked Ω I) (t : ℝ) (w : Ω) (hw : h.Admissible a w) :
    spinIntegral h u a t w = h.compensated exchangeMark (spinMark u) a t w := by
  apply congrArg₂ (· - ·)
  · apply sum_congr rfl
    intro r hr
    obtain ⟨hur,hn⟩ := (h.regular w).mem_jumps.mp hr
    exact oriented_spin (k.aux_allowed β hQ (hw r hur.1 hn)) _
  · apply integral_congr_ae
    filter_upwards [h.pre_time a t w] with r hr
    simp only [hr]
    exact (k.spin_charge β hQ (X r w) (u r w)).symm

theorem spinIntegral_linear (u : I → ℝ) (t : ℝ) (w : Ω) :
    spinIntegral h (fun _ _ => u) a t w = (k.auxSystem β hQ).dynkin X (spinLinear u) a t w := by
  rcases le_or_gt a t with ht|ht
  · rw [spinIntegral,dynkin_of_le ht,← h.left_integral,intervalIntegral.integral_of_le ht]
    exact congrArg (· - _) ((h.regular w).telescope ht (spinLinear u))
  have he : (h.regular w).jumps a t = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hr => by
      have hz := ((h.regular w).mem_jumps.mp hr).1; linarith
  simp [spinIntegral,StepPath.jumpSum,he,Set.Ioc_eq_empty_of_le ht.le,dynkin,ht.not_ge]

theorem spin_charge_path (u : Marked Ω I) (a t : ℝ) (w : Ω) :
    (k.auxSystem β hQ).compensating X exchangeMark (fun r v p => (spinMark u r v p)^2) a t w =
    ∫ r in Set.Ioc a t, k.auxBracket β Q (h.leftState r w) (u r w) := by
  apply integral_congr_ae
  filter_upwards [h.pre_time a t w] with r hr
  simp only [spinMark,spin_charge_square,hr]

theorem spin_jump (u : Marked Ω I) (t : ℝ) (w : Ω) :
    |h.compensated exchangeMark (spinMark u) a t w -
      h.leftComp exchangeMark (spinMark u) a t w| ≤ 4*‖u t w‖ := by
  rw [h.comp_jump]
  split
  · exact spinMark_bound (u := fun _ _ => u t w)
      (fun _ _ z => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ z) t w _
  rw [abs_zero]; positivity

variable [IsProbabilityMeasure μ] {u : Marked Ω I}
    (hu : PredictableMark h.past a u) (hc : 0 ≤ C) (hb : MarkBound u C) (hr : ℓ.Runs a)
include hu hc hb hr

theorem spin_martingale :
    let M := h.compensated exchangeMark (spinMark u) a
    let A := (k.auxSystem β hQ).compensating X exchangeMark (fun t w i => spinMark u t w i ^ 2) a
    Martingale M h.past μ ∧ (∀ t, MemLp (M t) 2 μ) ∧
    (∀ᵐ w ∂μ, ∀ t, spinIntegral h u a t w = M t w) ∧
    Martingale (fun t w => M t w ^ 2 - A t w) h.past μ ∧
    Pred h.past a A ∧ (∀ w, Continuous (fun t => A t w)) ∧
    (∀ t w, A t w = ∫ r in Set.Ioc a t, k.auxBracket β Q (h.leftState r w) (u r w)) := by
  have hp := spinMark_pred hu
  have hd := spinMark_bound hb
  have hx : 0 ≤ 4*C := by positivity
  refine ⟨h.compensated_martingale _ hp hd.localEnvelope hr,?_,
    (h.allowed hr).mono fun w hw t => spinIntegral_eq h u t w hw,
    h.quadratic_martingale _ hp hx hd hr,
    h.compensating_pred _ hp.square hd.square.localEnvelope hr,
    h.compensating_cont _ hp.square hd.square.localEnvelope,spin_charge_path h u a⟩
  intro t
  rcases le_total a t with ht|ht
  · exact h.compensated_allLp _ hx hd hp hr ht 2 (by norm_num)
  rw [h.compensated_before _ _ ht]
  exact MemLp.zero

end Kawasaki.Kac

