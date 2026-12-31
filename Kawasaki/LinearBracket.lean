import Kawasaki.MartingalePair
import Kawasaki.Predictable
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-! Continuous square-integrable martingales on a finite interval.
Covariation is expressed by the compensated product identity, with a
continuous predictable finite-variation compensator starting at zero. -/
open MeasureTheory Filter Set
open scoped Topology NNReal
noncomputable section
namespace Kawasaki
open JumpSystem
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c : ℝ}

structure SquareMartingale (P : Measure W) (𝓕 : Filtration ℝ m) (T : ℝ)
    (M : ℝ → W → ℝ) : Prop where
  zero : M 0 = 0
  cont : ∀ᵐ w ∂P, ContinuousOn (fun r => M r w) (Icc 0 T)
  mart : OnWindow P 𝓕 T M
  square : ∀ t ∈ Icc 0 T, Integrable (fun w => (M t w)^2) P

structure LinearBracket (P : Measure W) (𝓕 : Filtration ℝ m) (T : ℝ)
    (M L : ℝ → W → ℝ) (c : ℝ) : Prop where
  left : SquareMartingale P 𝓕 T M
  right : SquareMartingale P 𝓕 T L
  product : OnWindow P 𝓕 T (corrected M L c)

theorem SquareMartingale.completed (h : SquareMartingale P 𝓕 T M) :
    SquareMartingale P.completion (completedPast P 𝓕) T (fun t => M t ∘ project P) where
  zero := by rw [h.zero]; rfl
  cont := h.cont
  mart := h.mart.completed
  square t ht := ((project_preserving P).integrable_comp
    (h.square t ht).aestronglyMeasurable).mpr (h.square t ht)

theorem LinearBracket.completed (h : LinearBracket P 𝓕 T M L c) :
    LinearBracket P.completion (completedPast P 𝓕) T (fun t => M t ∘ project P)
      (fun t => L t ∘ project P) c :=
  ⟨h.left.completed,h.right.completed,h.product.completed⟩

omit [IsProbabilityMeasure P] in
theorem linear_predictable (𝓕 : Filtration ℝ m) (c : ℝ) :
    IsPredictable (afterStart 𝓕 0) (fun t _ => (t:ℝ)*c) :=
  predictable_continuous (U := fun t _ => t*c) (fun _ => stronglyMeasurable_const)
    (fun _ => continuous_id.mul continuous_const) 0

theorem linear_variation (c : ℝ) (hT : 0 ≤ T) :
    BoundedVariationOn (fun t : ℝ => t*c) (Icc 0 T) := by
  have he : LipschitzWith ‖c‖₊ (fun t : ℝ => t*c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← sub_mul,norm_mul,mul_comm]
    exact le_rfl
  rw [← uIcc_of_le hT]
  exact he.lipschitzOnWith.absolutelyContinuousOnInterval.boundedVariationOn

end Kawasaki
