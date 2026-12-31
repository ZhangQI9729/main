import Kawasaki.Driven

/-! Simultaneous causal responses at finitely many positive rates. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    {p : S → ℝ} {hsym : J.Symmetric p} {hp : ∀ x, 0 ≤ p x} {h1 : ∑ x, p x = 1}
    {a s t : ℝ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [MeasurableSpace S] 
    {Y : ℝ → Ω → ι → ℝ} {V : S → (ι → ℝ) → ι → ℝ}
    {g : Chain (JumpSystem.stationary hsym hp h1) μ X}

def responses (X : ℝ → Ω → S) (a : ι → ℝ) (f : ι → S → ℝ) (t : ℝ) (w : Ω) (i : ι) :=
  response X (a i) (f i) t w

def velocities (a : ι → ℝ) (f : ι → S → ℝ) (x : S) (z : ι → ℝ) (i : ι) :=
  f i x - a i*z i

variable [MeasurableSingletonClass S] [Nonempty S] [IsProbabilityMeasure μ]

theorem Chain.driven (g : Chain (stationary hsym hp h1) μ X)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (f : ι → S → ℝ) :
    Driven g (responses X a f) (velocities a f) where
  adapted t := by
    letI : MeasurableSpace Ω := g.past t
    exact measurable_pi_lambda _ fun i => g.response_adapted _ (f i) t
  stationary t := by
    let F (w : StepSample S) := (w.val 0,fun i => readPast (a i) (f i) w)
    have hm : Measurable F := ((measurable_pi_apply 0).comp measurable_subtype_coe).prodMk
      (measurable_pi_lambda _ fun i => readPast_meas _ (f i))
    have he (s : ℝ) : (fun w => (X s w,responses X a f s w)) = F ∘ g.shifted s := by
      refine funext fun w => Prod.ext ?_ (funext fun i => g.response_read _ _ _ _)
      change X s w = X (s+0) w
      rw [add_zero]
    rw [he,he,← Measure.map_map hm (g.shifted_meas _),
      ← Measure.map_map hm (g.shifted_meas _),g.shifted_law t 0]
  bounded := by
    let C (i : ι) := ‖f i‖/a i
    refine ⟨‖C‖,norm_nonneg _,fun t w => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => ?_⟩
    rw [Real.norm_eq_abs]
    exact (response_abs (ha i) X (f i) t w).trans
      ((le_abs_self (C i)).trans (norm_le_pi_norm C i))
  incr := by
    let L (i : ι) := 2*‖f i‖
    refine ⟨‖L‖,norm_nonneg _,fun s t hst w => (pi_norm_le_iff_of_nonneg
      (mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hst))).mpr fun i => ?_⟩
    rw [Real.norm_eq_abs]
    exact (g.response_diff (ha i) (f i) hst w).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self (L i)).trans (norm_le_pi_norm L i)) (sub_nonneg.mpr hst))
  right := ae_of_all _ fun w s => hasDerivWithinAt_pi.mpr fun i => g.response_right (ha i) _ s w

end Kawasaki.JumpSystem
