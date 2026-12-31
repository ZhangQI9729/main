import Kawasaki.ConvolutionSegments
import Kawasaki.TimeGridGlobal

/-! Continuous two-sided Brownian coordinates on the given space, with no additional continuity assumption. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {f g : ℝ → ℝ} {u v : ℝ}

def raw (ξ : Isonormal P SpaceTime) (a d : ℝ) (i : RealMode) (t : ℝ) :=
  fun w => ξ.action (axis a d i t) w

omit [IsProbabilityMeasure P] in
theorem raw_diff (ξ : Isonormal P SpaceTime) (a d : ℝ) (i : RealMode) (hst : s ≤ t) :
    (fun w => raw ξ a d i t w - raw ξ a d i s w) =ᵐ[P] ξ.action (edge a d i s t) := by
  rw [← axis_diff a d i hst,map_sub]
  exact (Lp.coeFn_sub _ _).symm

theorem raw_moment (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d)
    (i : RealMode) (hst : s ≤ t) (p : ℕ) :
    (∫ w, ‖raw ξ a d i t w - raw ξ a d i s w‖^(2*p) ∂P) ≤
      (2*(p:ℝ))^p * (t-s)^p := by
  let x := edge a d i s t
  have hl : MeasurePreserving (ξ.action x) P (Quadratic.law (t-s)) := by
    rw [← edge_norm ha hd i hst]
    exact ⟨(Lp.stronglyMeasurable _).measurable,ξ.gaussian _⟩
  rw [← mul_pow]
  refine le_trans (le_of_eq ?_) (Chaos.gauss_moment hl (sub_nonneg.mpr hst) p)
  apply integral_congr_ae
  filter_upwards [raw_diff ξ a d i hst] with w hw
  rw [hw,Real.norm_eq_abs,(even_two_mul p).pow_abs]

theorem brownian_modification (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d)
    (i : RealMode) :
    ∃ B : ℝ → Ω → ℝ, (∀ t, Measurable (B t)) ∧ (∀ w, Continuous fun t => B t w) ∧
      B 0 = 0 ∧ ∀ t, B t =ᵐ[P] raw ξ a d i t := by
  have hm (t) := (Lp.stronglyMeasurable (ξ.action (axis a d i t))).measurable
  have hi (t) : AllLp P (raw ξ a d i t) :=
    fun p hp => (memLp_id_gaussianReal' p hp).comp_measurePreserving
      (MeasurePreserving.mk (hm t) (ξ.gaussian _))
  obtain ⟨Y,hY,hc,he⟩ := TimeGrid.global (p := 3) le_rfl (B := (2*((3:ℕ):ℝ))^3)
    (by positivity) hm hi (fun _ _ hst => raw_moment ξ ha hd i hst _)
  have h0 : raw ξ a d i 0 =ᵐ[P] 0 := by
    have h : axis a d i 0 = 0 := by
      rw [axis,← norm_eq_zero,← sq_eq_zero_iff,channel_norm ha hd]
      simp [signed]
    unfold raw
    rw [h,map_zero]
    exact Lp.coeFn_zero _ _ _
  refine ⟨fun t => Y t - Y 0,fun t => (hY t).sub (hY 0),fun w =>
    (hc w).sub continuous_const,sub_self _,fun t => ?_⟩
  filter_upwards [he t,(he 0).trans h0] with w ht hz
  simp [ht,hz,raw]

end Kawasaki.Convolution

