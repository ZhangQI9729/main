import Kawasaki.ClassicalInitial

/-! Compatibility of the distribution action with integration, including the actual interpolated fields. -/
open MeasureTheory Filter Real UnitAddTorus
open scoped Topology ContDiff Real
noncomputable section
namespace Kawasaki.TorusDist
variable {u : Spectrum} {f : C(Torus,ℂ)} {k : Frequency} {m : ℕ}
open scoped ComplexConjugate
variable {F : Torus → ℂ}

def regularPair (hF : Integrable F haarTorus) : C(Torus,ℂ) →L[ℂ] ℂ := by
  have hi (g : C(Torus,ℂ)) : Integrable (fun x => F x * g x) haarTorus :=
    hF.mul_bdd g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)
  let L : C(Torus,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ x, F x * g x ∂haarTorus
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply,mul_add]
        exact integral_add (hi f) (hi g)
      map_smul' := fun c g => by
        simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply,← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ => by ring) }
  refine L.mkContinuous (∫ x, ‖F x‖ ∂haarTorus) fun g => ?_
  change ‖∫ x, F x * g x ∂haarTorus‖ ≤ _
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hF.norm.mul_const _)
  exact ae_of_all _ fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (norm_nonneg _)

theorem action_integral (w : TorusDist) (hF : Integrable F haarTorus)
    (he : ∀ k, w.modes k = ∫ x, F x * conj (charT k x) ∂haarTorus) (φ : Test) :
    w.action φ = ∫ x, F x * φ.val x ∂haarTorus := by
  have h := (regularPair hF).hasSum (fourierT_inversion φ.val φ.property.rapid.summable)
  apply Eq.trans _ h.tsum_eq
  apply tsum_congr
  intro k
  rw [map_smul,smul_eq_mul,he]
  simp only [charT_neg,starRingEnd_apply,star_star]
  exact mul_comm _ _

theorem grid_action {N : ℕ} (K : Kac (Grid N)) (d b : ℝ) (σ : Config (Grid N)) (φ : Test) :
    (classical (grid K d b σ)).eval φ =
      ∫ x, extension (fun x => (K.gridX d b σ x : ℂ)) x * φ.val x ∂haarTorus := by
  let f := extension (fun x => (K.gridX d b σ x : ℂ))
  apply action_integral (grid K d b σ)
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro k
  rw [modes_grid]
  rfl

end Kawasaki.TorusDist

