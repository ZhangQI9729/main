import Kawasaki.ConvolutionJointLaw

/-! Continuous versions under the transferred convolution law. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {f g : ℝ → ℝ} {u v : ℝ}
variable {B : RealMode → ℝ → Ω → ℝ} {ι : Type} [Fintype ι]
variable {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {B' : RealMode → ℝ → Ω' → ℝ} {n : ℕ}
open JumpSystem
open Finset hiding Ioc Icc Ioo Iic Ioi
variable {l m : ℕ}
variable {F : ℝ → Sample → RealMode → ℝ}
variable {X : Ω → ℝ → RealMode → ℝ}
variable {η : Isonormal Q SpaceTime} {ρ : Plane → ℝ} {H : Cutoff ρ}
  {Z : Ω → C(Window T,Spectrum)}
open scoped ComplexConjugate
namespace JointLaw
variable (h : JointLaw P X η a d hν)
include h

omit [IsProbabilityMeasure P] in
theorem all (ha : 0 < a) (hd : 0 < d) (t : ℝ) (i : RealMode) :
    AllLp P (fun w => X w t i) :=
  fun p hp => (Quadratic.allLp _ i p hp).comp_measurePreserving (h.marginal ha hd t)

omit [IsProbabilityMeasure P] in
theorem moment (ha : 0 < a) (hd : 0 < d) (hst : s ≤ t) (i : RealMode) (p : ℕ) :
    (∫ w, ‖X w t i - X w s i‖^(2*p) ∂P) ≤
      (2*(p:ℝ)*(1/(a*d^2)*rate i))^p * (t-s)^p :=
  (h.observe (fun x => ‖x t i-x s i‖^(2*p)) (by fun_prop)).trans_le
    (Convolution.moment η ha hd hν hst i p)

theorem coordinate (ha : 0 < a) (hd : 0 < d) (i : RealMode) :
    ∃ y : ℝ → Ω → ℝ, (∀ t, Measurable (y t)) ∧ (∀ w, Continuous fun t => y t w) ∧
      ∀ t, ∀ᵐ w ∂P, y t w = X w t i := by
  have hr := rate_pos i
  have hm (t : ℝ) : Measurable (fun w => X w t i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply t).comp h.measurable)
  exact TimeGrid.global (p := 3) le_rfl (B := (2*((3:ℕ):ℝ)*(1/(a*d^2)*rate i))^3)
    (by positivity) hm (fun t => h.all ha hd t i) (fun _ _ ht => h.moment ha hd ht i _)

theorem path (ha : 0 < a) (hd : 0 < d) (M : ℝ) (hT : 0 < T) :
    ∃ Z : Ω → C(Window T,Spectrum), StronglyMeasurable Z ∧
      ∀ t, ∀ᵐ w ∂P, Z w t = assemble M (X w t.val) := by
  letI : MeasurableSpace C(Window T,ℝ) := borel _
  letI : BorelSpace C(Window T,ℝ) := ⟨rfl⟩
  choose y hm hc hy using h.coordinate ha hd
  let Y (w : Ω) (i : RealMode) : C(Window T,ℝ) :=
    ⟨fun t => y i t.val w,(hc i w).comp continuous_subtype_val⟩
  obtain ⟨z,hz⟩ := window_embedding (E := ℝ) hT.le
  have hY : Measurable Y := measurable_pi_lambda _ fun i =>
    hz.measurable_comp_iff.mp (measurable_pi_lambda _ fun _ => hm i _)
  refine ⟨join M ∘ Y,(join_cont M).comp_stronglyMeasurable hY.stronglyMeasurable,fun t => ?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => hy i t.val)] with w hw
  exact congrArg (assemble (M:ℂ)) (funext hw)

end JointLaw

end Kawasaki.Convolution

