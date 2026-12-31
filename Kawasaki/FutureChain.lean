import Kawasaki.ChangedChain
import Kawasaki.PastSample

/-! The law on all future times depends only on the initial law and generator. -/
open MeasureTheory Filter Finset
open scoped ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω Λ : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ ℓ' : J.Schedule} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} {X : ℝ → Ω → S} {Y : ℝ → Λ → S}

theorem Chain.future [DecidableEq S] (hx : Chain ℓ μ X) (hr : ℓ.Runs 0)
    (p : S → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) (he : ℓ.mass 0 = p) :
    Chain (J.fromMass p hp h1) μ (forwardPath X) := by
  refine ⟨⟨fun _ _ => hx.event _ _,fun D => ?_⟩,fun w => (hx.regular w).forward⟩
  constructor
  · intro t _ f
    change (∫ w, f (X (max 0 t) w) ∂μ) = ∑ y, (∑ x, p x*J.transition (max 0 t) x y) * f y
    rw [hx.marginal,← ℓ.evolve 0 _ (le_max_left 0 t) f,hr _ (le_max_left _ _),hr 0 le_rfl,
      sub_zero,he]
    simp only [sum_mul]
    conv_rhs => rw [sum_comm]
    simp only [mul_assoc,← mul_sum,J.transition_apply]
  · intro s hs t ht hst F hF f
    let G := fun w : ℝ → S => F (fun r => w (max 0 r))
    have hG : OnPast (D.image (max 0)) (max 0 s) G :=
      fun w v e => hF _ _ fun r h hs => e _ (mem_image_of_mem _ h) (max_le_max le_rfl hs)
    have ha := (hx.laws _).markov_le (mem_image_of_mem (max 0) hs)
      (mem_image_of_mem (max 0) ht) (max_le_max le_rfl hst.le) hG f
    rw [hr _ (le_max_left _ _),hr _ (le_max_left _ _)] at ha
    exact ha

theorem Chain.same_initial [MeasurableSpace S] [MeasurableSingletonClass S]
    (hx : Chain ℓ μ X) (hy : Chain ℓ' ν Y) (he : μ.map (X 0) = ν.map (Y 0)) :
    ℓ.mass 0 = ℓ'.mass 0 := by
  classical
  funext x
  have h := congrArg (fun p : Measure S => ∫ y, point x y ∂p) he
  dsimp only at h
  rw [integral_map (hx.measurable 0).aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    integral_map (hy.measurable 0).aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    hx.marginal,hy.marginal] at h
  simpa [point,mul_ite] using h

end Kawasaki.JumpSystem

