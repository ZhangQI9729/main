import Kawasaki.MarkBounds

/-! Scalar change of variables for a finite-activity marked integral.
The continuous compensator may use a different integrand G, as in
the exponential martingale. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem.Chain
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I}
    {a b : ℝ} (h : Chain ℓ μ X) (label : S → S → I)

theorem mark_ito (F : Marked Ω I) (hg : PredictableMark h.past a G)
    (he : MarkEnvelope μ a b G) (hab : a ≤ b)
    {φ dφ : ℝ → ℝ} (hf : ∀ x, HasDerivAt φ (dφ x) x) (hd : Continuous dφ) (w : Ω) :
    let U := fun t => h.leftJumps label F a t w - J.compensating X label G a t w
    φ (h.jumping label F a b w - J.compensating X label G a b w) - φ 0 =
      (h.regular w).jumpSum a b (fun t =>
        φ (U t + F t w (label (h.leftState t w) (X t w))) - φ (U t)) -
        ∫ t in Set.Ioc a b, dφ (U t) * J.charge label (X t w) (G t w) := by
  let q (t : ℝ) := J.charge label (X t w) (G t w)
  let y (t : ℝ) := F t w (label (h.leftState t w) (X t w))
  let A (t : ℝ) := ∫ r in a..t, q r
  have hi : IntervalIntegrable q volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (h.charge_integrable label hg he le_rfl w)
  have hu := (h.regular w).jump_ito y hf hd hab (ACRate.primitive hi)
  have hA {r : ℝ} (hr : a ≤ r) : A r = J.compensating X label G a r w :=
    intervalIntegral.integral_of_le hr
  have hz : A a = 0 := intervalIntegral.integral_same
  change φ (_ - A b) - φ (0-A a) = _ at hu
  rw [hz,sub_zero,hA hab] at hu
  refine hu.trans (congrArg₂ (· - ·) ?_ ?_)
  · apply sum_congr rfl
    intro t ht
    simp only [intervalIntegral.integral_of_le ((h.regular w).mem_jumps.mp ht).1.1.le]
    rfl
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [intervalIntegral.integral_of_le ht.1.le]
    rfl

theorem compensated_ito (hf : PredictableMark h.past a F)
    (he : MarkEnvelope μ a b F) (hab : a ≤ b)
    {φ dφ : ℝ → ℝ} (hd : ∀ x, HasDerivAt φ (dφ x) x) (hc : Continuous dφ) (w : Ω) :
    φ (h.compensated label F a b w) - φ 0 =
      h.jumping label (fun t v i => φ (h.leftComp label F a t v + F t v i) -
        φ (h.leftComp label F a t v)) a b w -
      J.compensating X label (fun t v i => dφ (h.leftComp label F a t v) * F t v i) a b w := by
  refine (h.mark_ito label F hf he hab hd hc w).trans (congrArg₂ (· - ·) rfl ?_)
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  simp only [charge,mul_sum,leftComp]
  exact sum_congr rfl fun i _ => by ring

end Kawasaki.JumpSystem.Chain

