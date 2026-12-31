import Kawasaki.PredProcess

/-! Compensation for signed predictable scalars, with an integrable
random bound. Applies also to products with left limits of martingales. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem.Chain
open PredSpace
variable {Ω S B : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {m : MeasurableSpace Ω} {ℓ : J.Schedule} {μ : Measure Ω}
    {X : ℝ → Ω → S} {G : S → S → ℝ} {a u b : ℝ} {f : ℝ → Ω → ℝ}
    (h : Chain ℓ μ X)

def scalarJumps (G : S → S → ℝ) (f : ℝ → Ω → ℝ) (u b : ℝ) (w : Ω) :=
  (h.regular w).jumpSum u b (fun t => G (h.leftState t w) (X t w) * f t w)

def scalarCost (J : JumpSystem S B) (X : ℝ → Ω → S) (G : S → S → ℝ)
    (f : ℝ → Ω → ℝ) (u b : ℝ) (w : Ω) :=
  ∫ t in Set.Ioc u b, J.diagonal G (X t w) * f t w

variable (hp : ∀ x y, 0 ≤ G x y) (hg : ∀ x, G x x = 0)
    (hf : Pred h.past a f) (hau : a ≤ u)
include hp hf hau

theorem atoms_lift (w : Ω) :
    (∫ p, lift h.past a f p ∂h.atoms a u b G w) = h.scalarJumps G f u b w := by
  rw [h.atoms_integral hp w hf]
  exact sum_congr rfl fun t ht => congrArg (_ * ·)
    (lift_atTime _ _ _ (hau.trans ((h.regular w).mem_jumps.mp ht).1.1.le) _)

include hg

theorem costs_lift (w : Ω) :
    (∫ p, lift h.past a f p ∂h.costs a u b G w) = scalarCost J X G f u b w := by
  rw [h.costs_integral hp hg w hf]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
    congrArg (_ * ·) (lift_atTime _ _ _ (hau.trans ht.1.le) _)

variable [IsProbabilityMeasure μ] [Nonempty S]
    (hr : ℓ.Runs u) (hub : u ≤ b)
include hr hub

theorem scalar_adapted :
    Measurable[h.past b] (h.scalarJumps G f u b) ∧
    Measurable[h.past b] (scalarCost J X G f u b) := by
  have hc := h.compensation hp hg hr hau hub
  rw [← funext (h.atoms_lift hp hf hau),← funext (h.costs_lift hp hg hf hau)]
  exact ⟨measurable_random_integral hc.left hf,measurable_random_integral hc.right hf⟩

theorem scalar_compensation (hen : Envelope μ u b f) :
    Integrable (h.scalarJumps G f u b) μ ∧ Integrable (scalarCost J X G f u b) μ ∧
    (∫ w, h.scalarJumps G f u b w ∂μ) = ∫ w, scalarCost J X G f u b w ∂μ := by
  have hc := h.compensation hp hg hr hau hub
  rw [← funext (h.atoms_lift hp hf hau),← funext (h.costs_lift hp hg hf hau)]
  apply hc.integral hf
  · apply Eventually.of_forall
    intro w
    rw [h.costs_integrable hp hg w hf]
    refine ((hen.interval hf hau w).bdd_mul (h.time_measurable w (J.diagonal G)).aestronglyMeasurable
      (c := ‖J.diagonal G‖) (Eventually.of_forall fun t => norm_le_pi_norm _ _)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [lift_atTime _ _ _ (hau.trans ht.1.le)]
  · have hm := (measurable_random_integral hc.right (Measurable.norm hf)).mono (h.past.le b) le_rfl
    obtain ⟨H,hH,he⟩ := hen
    apply ((hH.abs.const_mul ‖J.diagonal G‖).mul_const (b-u)).mono' hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro w
    rw [h.costs_integral hp hg w (Measurable.norm hf),← intervalIntegral.integral_of_le hub,
      ← abs_of_nonneg (sub_nonneg.mpr hub)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hub] at ht
    rw [norm_mul,norm_norm,lift_atTime _ _ _ (hau.trans ht.1.le),Real.norm_eq_abs (f t w)]
    exact mul_le_mul (norm_le_pi_norm _ _) ((he w t ht).trans (le_abs_self _)) (abs_nonneg _) (norm_nonneg _)

end Kawasaki.JumpSystem.Chain

