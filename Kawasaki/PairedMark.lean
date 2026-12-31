import Kawasaki.PairedIto
import Kawasaki.MarkIto
import Kawasaki.Hermite

/-! A finite activity compensated marked integral paired with the sum of its squared jumps. -/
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

def jumpPower (F : Marked Ω I) (k : ℕ) : Marked Ω I := fun s w i => F s w i ^ k

theorem paired_mark (hf : PredictableMark h.past a F) (he : MarkEnvelope μ a b F)
    (hab : a ≤ b) {φ dφ : ℝ → ℝ → ℝ} {r : ℝ → ℝ}
    (hd : ∀ x v, HasDerivAt (fun u => φ u v) (dφ x v) x)
    (hc : ∀ v, Continuous (fun x => dφ x v))
    (hr : ∀ x v z, φ (x+z) (v+z^2) - φ x v = dφ x v*z + r z) (w : Ω) :
    φ (h.compensated label F a b w) (h.jumping label (jumpPower F 2) a b w) - φ 0 0 =
      h.compensated label (fun t u i =>
        dφ (h.leftComp label F a t u) (h.leftJumps label (jumpPower F 2) a t u) * F t u i) a b w +
      h.jumping label (fun t u i => r (F t u i)) a b w := by
  let q (t : ℝ) := J.charge label (X t w) (F t w)
  let y (t : ℝ) := F t w (label (h.leftState t w) (X t w))
  let A (t : ℝ) := ∫ s in a..t, q s
  have hi : IntervalIntegrable q volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (h.charge_integrable label hf he le_rfl w)
  have hu := (h.regular w).paired y (fun t => y t^2) hd hc hab (ACRate.primitive hi)
  have hA {s : ℝ} (hs : a ≤ s) : A s = J.compensating X label F a s w :=
    intervalIntegral.integral_of_le hs
  have hz : A a = 0 := intervalIntegral.integral_same
  change φ (_ - A b) _ - φ (0-A a) 0 = _ at hu
  rw [hz,sub_zero,hA hab] at hu
  apply hu.trans
  rw [compensated,sub_add_eq_add_sub]
  apply congrArg₂ (· - ·)
  · unfold jumping StepPath.jumpSum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    dsimp only
    rw [hr,intervalIntegral.integral_of_le ((h.regular w).mem_jumps.mp ht).1.1.le]
    rfl
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [intervalIntegral.integral_of_le ht.1.le,charge,mul_sum,leftComp,
      leftJumps,compensating,jumpPower,q,y]
    exact sum_congr rfl fun i _ => by ring

theorem comp_const (F : Marked Ω I) (a b c : ℝ) (w : Ω) :
    h.compensated label (fun t u i => c * F t u i) a b w =
    c * h.compensated label F a b w := by
  simp only [compensated,jumping,StepPath.jumpSum,compensating,charge,mul_sub,
    mul_left_comm _ c,← mul_sum,integral_const_mul]



end Kawasaki.JumpSystem.Chain

