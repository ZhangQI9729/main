import Kawasaki.EnergyVolterraInverse

/-! The Fréchet derivative of pointwise composition on continuous phase paths. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}

def applyAlong (L : C(Window T, Phase →L[ℝ] Phase)) :
    Trajectory T →L[ℝ] Trajectory T :=
  LinearMap.mkContinuous
    { toFun := fun X => ⟨fun t => L t (X t),L.continuous.clm_apply X.continuous⟩
      map_add' := fun X Y => ContinuousMap.ext fun t => map_add (L t) (X t) (Y t)
      map_smul' := fun c X => ContinuousMap.ext fun t => map_smul (L t) c (X t) }
    ‖L‖ (fun X => (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
      ((L t).le_opNorm (X t)).trans (mul_le_mul (L.norm_coe_le_norm t) (X.norm_coe_le_norm t)
        (norm_nonneg (X t)) (norm_nonneg L)))

theorem field_derivative_control (hF : ContDiff ℝ 1 F) (X : Trajectory T)
    {ε : ℝ} (he : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ t, ∀ p ∈ Metric.ball (X t) δ,
      ‖fderiv ℝ F p - fderiv ℝ F (X t)‖ ≤ ε := by
  let L : C(Phase,Phase →L[ℝ] Phase) := ⟨_,hF.continuous_fderiv one_ne_zero⟩
  obtain ⟨δ,hδ,hl⟩ := (Metric.continuousAt_iff (f := fun Z : Trajectory T => L.comp Z) (a := X)).mp
    L.continuous_postcomp.continuousAt ε he
  refine ⟨δ,hδ,fun t p hp => ?_⟩
  let Y := ContinuousMap.const (Window T) (p-X t) + X
  have hy : dist Y X < δ := by
    rw [dist_eq_norm,show Y-X = ContinuousMap.const (Window T) (p-X t) from add_sub_cancel_right _ _]
    exact lt_of_le_of_lt ((ContinuousMap.norm_le _ (norm_nonneg (p-X t))).mpr fun _ => le_rfl)
      (by rw [← dist_eq_norm]; exact hp)
  have hw := (ContinuousMap.dist_le he.le).mp (hl hy).le t
  change dist (L (Y t)) (L (X t)) ≤ ε at hw
  rw [show Y t = p from sub_add_cancel p (X t),dist_eq_norm] at hw
  exact hw

theorem pointwise_derivative (hF : ContDiff ℝ 1 F) (X : Trajectory T) :
    HasStrictFDerivAt (fun Y : Trajectory T => (⟨F,hF.continuous⟩ : C(Phase,Phase)).comp Y)
      (applyAlong ⟨fun t => fderiv ℝ F (X t),
        (hF.continuous_fderiv one_ne_zero).comp X.continuous⟩) X := by
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hδ,h⟩ := field_derivative_control hF X he
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds X hδ)
    (Metric.ball_mem_nhds X hδ)] with z hz
  apply (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg _))).mpr
  intro t
  have hx : z.1 t ∈ Metric.ball (X t) δ :=
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist t) hz.1
  have hy : z.2 t ∈ Metric.ball (X t) δ :=
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist t) hz.2
  exact (Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => hF.differentiable one_ne_zero x) (h t) (convex_ball _ _) hy hx).trans
      (mul_le_mul_of_nonneg_left ((z.1-z.2).norm_coe_le_norm t) he.le)

end Kawasaki.Energy

