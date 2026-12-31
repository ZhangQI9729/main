import Kawasaki.PowerPathBound
import Kawasaki.PowerAbsorption

/-! Sharp time scaling for the running maximum of compensated
marked integrals, with the actual predictable variation. -/
open MeasureTheory Real Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem.Chain
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F : Marked Ω I}
    {a b C p : ℝ} [Nonempty S] [IsProbabilityMeasure μ]
    (h : Chain ℓ μ X) (label : S → S → I)
    (hf : PredictableMark h.past a F) (hc : 0 ≤ C) (hb : MarkBound F C) (hr : ℓ.Runs a)
    (hab : a ≤ b)
include hf hb hr hab

theorem variation_integrable (hp : 0 ≤ p) :
    Integrable (fun w => J.variation X label F a b w ^ p) μ := by
  have hm := (h.mark_adapted label hf.square hb.square.envelope le_rfl hr hab).2
  have hh : Measurable (J.variation X label F a b) := hm.mono (h.past.le b) le_rfl
  refine Integrable.of_bound (hh.pow_const p).aestronglyMeasurable
    ((J.ceiling*C^2*(b-a))^p) (Eventually.of_forall fun w => ?_)
  rw [norm_eq_abs,abs_of_nonneg (rpow_nonneg (variation_nonneg _ _ _ _ _ _ _) _)]
  exact rpow_le_rpow (variation_nonneg _ _ _ _ _ _ _) ((le_abs_self _).trans
    (compensating_bound J X label (sq_nonneg C) hb.square ⟨hab,le_rfl⟩ w)) hp

include hc

theorem peak_doob (hp : 2 ≤ p) :
    Integrable (fun w => peak (h.compensated label F a) a b w ^ p) μ ∧
    (∫ w, peak (h.compensated label F a) a b w ^ p ∂μ) ≤
      4^p * ∫ w, |h.compensated label F a b w|^p ∂μ := by
  apply doob (h.compensated_martingale label hf hb.localEnvelope hr)
    (h.comp_regular label hc hb hf b) hab hp
  simpa only [norm_eq_abs] using (h.compensated_allLp label hc hb hf hr hab).norm_rpow
    (by linarith : 0 ≤ p)

theorem mark_maximal (hp : 2 ≤ p) :
    (∫ w, peak (h.compensated label F a) a b w ^ p ∂μ) ≤
      2*(2*jumpCost p)^(p/2) * (∫ w, J.variation X label F a b w ^ (p/2) ∂μ) +
      2*jumpCost p * ∫ w, J.compensating X label (powerMark p F) a b w ∂μ := by
  let P := peak (h.compensated label F a) a b
  let V := J.variation X label F a b
  let H := J.compensating X label (powerMark p F) a b
  let R := remainderMark p (h.leftComp label F a) F
  let D := J.compensating X label R a b
  obtain ⟨hP,hd⟩ := h.peak_doob label hf hc hb hr hab hp
  obtain ⟨hrp,hre,hD,he⟩ := h.power_identity label hf hc hb hr hab hp
  rw [he] at hd
  have h0 : 0 ≤ p := by linarith
  have hV := h.variation_integrable label hf hb hr hab (half_pos (by linarith : 0 < p)).le
  have hH := (h.mark_compensation label (hf.power p) (hb.power h0).envelope le_rfl hr hab).2.1
  have hu (w : Ω) :
      4^p*D w ≤ P w^p/2 + (2*jumpCost p)^(p/2) * V w^(p/2) + jumpCost p*H w :=
    jump_absorb hp ((h.comp_regular label hc hb hf b).nonneg hab w)
      (variation_nonneg _ _ _ _ _ _ _) (h.power_path label hf hc hb hp w
        (h.charge_integrable label hrp (hre b hab) le_rfl w))
  have h1 := hP.div_const 2
  have h2 := hV.const_mul ((2*jumpCost p)^(p/2))
  have h3 := hH.const_mul (jumpCost p)
  have hi := integral_mono (hD.const_mul ((4:ℝ)^p)) ((h1.add h2).add h3) hu
  rw [integral_add' (h1.add h2) h3,integral_add' h1 h2] at hi
  simp only [integral_const_mul,integral_div] at hi
  linarith only [hi,hd]

end Kawasaki.JumpSystem.Chain

