import Kawasaki.OrderedMark

/-! Finite interval Kailath–Segall identities and the cubic correction, obtained directly from paired change of variables. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I}
    {a b t C : ℝ}
namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)

theorem jump_square (hf : PredictableMark h.past a F) (he : MarkEnvelope μ a b F)
    (hab : a ≤ b) (w : Ω) :
    H 2 (h.compensated label F a b w) (h.jumping label (jumpPower F 2) a b w) =
      h.iterated label F a 2 b w := by
  have hi := h.paired_mark label hf he hab (φ := H 2) (r := 0) (H_deriv 2)
    (by intro v; simp; fun_prop) (by intro x v z; simp [H_two]; ring) w
  have hz : h.jumping label (fun _ _ _ => 0) a b w = 0 := by simp [jumping,StepPath.jumpSum]
  rw [show H 2 0 0 = 0 by norm_num [H_two],sub_zero] at hi
  simp only [Pi.zero_apply,hz,add_zero,show 2-1=1 by decide,H_one,Nat.cast_ofNat,mul_assoc] at hi
  rw [hi,h.comp_const,iterated,orderedMark,orderedMark]
  norm_num

variable [IsProbabilityMeasure μ] [Nonempty S]
variable (hc : 0 ≤ C) (hb : MarkBound F C) (hf : PredictableMark h.past a F) (hr : ℓ.Runs a)
include hc hb hf hr

theorem left_square (t : ℝ) (w : Ω) :
    H 2 (h.leftComp label F a t w) (h.leftJumps label (jumpPower F 2) a t w) =
      2 * h.leftComp label (h.orderedMark label F a 1) a t w := by
  obtain ⟨v,hv,hv'⟩ := (h.regular w).left_sum a t
    (fun r => (jumpPower F 2) r w (label (h.leftState r w) (X r w)))
  have hQ : Tendsto (fun s => h.jumping label (jumpPower F 2) a s w)
      (𝓝[<] t) (𝓝 (h.leftJumps label (jumpPower F 2) a t w)) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [Ioo_mem_nhdsLT hv] with s hs
    exact hv' _ hs.1 hs.2
  have hM := h.compensated_left label hf hb.localEnvelope t w
  have hI := (h.compensated_left label (h.ordered_pred label hc hb hf hr 1)
    (h.ordered_envelope label hc hb a 1) t w).const_mul 2
  rw [H_two]
  refine tendsto_nhds_unique ((hM.pow 2).sub hQ) (hI.congr' ?_)
  refine Eventually.of_forall fun s => ?_
  rcases le_total a s with hs|hs
  · have he := h.jump_square label hf hb.envelope hs w
    rw [H_two,iterated] at he
    norm_num at he
    exact he.symm
  simp only [h.compensated_before label _ hs,h.jumping_before label _ hs,Pi.zero_apply,
    mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0)]

theorem jump_cube (hab : a ≤ b) (w : Ω) :
    H 3 (h.compensated label F a b w) (h.jumping label (jumpPower F 2) a b w) +
      2 * h.jumping label (jumpPower F 3) a b w = h.iterated label F a 3 b w := by
  have hi := h.paired_mark label hf hb.envelope hab (φ := H 3) (r := fun z => -(2*z^3))
    (H_deriv 3) (by intro v; simp [H_two]; fun_prop)
    (by intro x v z; norm_num [H_three,H_two]; ring) w
  have hz : h.jumping label (fun s v i => -(2*F s v i^3)) a b w =
      -(2*h.jumping label (jumpPower F 3) a b w) := by
    simp only [jumping,StepPath.jumpSum,jumpPower,sum_neg_distrib,mul_sum]
  rw [show H 3 0 0 = 0 by norm_num [H_three],sub_zero,hz] at hi
  simp only [show (3:ℕ)-1=2 by decide,Nat.cast_ofNat,h.left_square label hc hb hf hr,mul_assoc] at hi
  rw [hi,h.comp_const,h.comp_const,iterated]
  norm_num
  ring_nf
  rfl

end Kawasaki.JumpSystem.Chain

