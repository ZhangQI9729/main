import Kawasaki.Sampled

/-! Second moment of a radial density. The plane is represented as ℝ × ℝ, so the
Euclidean squared radius is written out explicitly. -/
open MeasureTheory Set Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {F : Plane → ℝ} {R a : ℝ}

def radiusSq (x : Plane) := x.1 ^ 2 + x.2 ^ 2

theorem RadialProfile.compact (h : RadialProfile F R) : HasCompactSupport F := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) |R|)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact h.box x hx

theorem RadialProfile.spatial_moment (h : RadialProfile F R) :
    (∫ x, radiusSq x * F x) = 2 * moment2 F := by
  have hi (g : Plane → ℝ) (hg : Continuous g) : Integrable (fun x => F x * g x) :=
    (h.continuous.mul hg).integrable_of_hasCompactSupport (h.compact.mul_right (f' := g))
  have he : (∫ x, F x * x.2^2) = moment2 F := by
    rw [moment2,Measure.volume_eq_prod,← integral_prod_swap (f := fun x : Plane => F x * x.1^2)]
    exact integral_congr_ae (ae_of_all _ fun x =>
      congrArg (· * x.2^2) (h.radial x x.swap (add_comm _ _)))
  simp only [radiusSq,mul_comm _ (F _),mul_add]
  rw [integral_add (hi _ (continuous_fst.pow 2)) (hi _ (continuous_snd.pow 2)),he,two_mul]
  rfl

structure CriticalProfile (F : Plane → ℝ) : Prop extends RadialProfile F 3 where
  smooth : ContDiff ℝ ∞ F
  inside : ∀ x ∈ tsupport F, radiusSq x < 9
  bounded : ∀ x, F x ≤ 1
  moment : (∫ x, radiusSq x * F x) = 4

theorem CriticalProfile.second (h : CriticalProfile F) : moment2 F = 2 := by
  linarith [h.toRadialProfile.spatial_moment,h.moment]

theorem CriticalProfile.diffusion (h : CriticalProfile F) (a : ℝ) :
    moment2 F / (4*a*(Real.sqrt 2)^2) = 1/(4*a) := by
  rw [h.second,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

end Kawasaki

