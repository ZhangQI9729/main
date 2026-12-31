import Kawasaki.StationaryFilter

/-! A stationary continuous component between impulses. All bounds
in this definition concern just one fixed finite state space. -/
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

structure Driven (g : Chain (JumpSystem.stationary hsym hp h1) μ X) (Y : ℝ → Ω → ι → ℝ)
    (V : S → (ι → ℝ) → ι → ℝ) : Prop where
  adapted : ∀ t, Measurable[g.past t] (Y t)
  stationary : ∀ t, μ.map (fun w => (X t w,Y t w)) = μ.map (fun w => (X 0 w,Y 0 w))
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t w, ‖Y t w‖ ≤ C
  incr : ∃ L : ℝ, 0 ≤ L ∧ ∀ s t, s ≤ t → ∀ w, ‖Y t w - Y s w‖ ≤ L*(t-s)
  right : ∀ᵐ w ∂μ, ∀ s, HasDerivWithinAt (fun t => Y t w) (V (X s w) (Y s w)) (Ici s) s

namespace Driven
variable (h : Driven g Y V)
include h

theorem measurable (t : ℝ) : Measurable (Y t) := (h.adapted t).mono (g.past.le t) le_rfl

theorem pair (t : ℝ) : Measurable (fun w => (X t w,Y t w)) :=
  (g.measurable t).prodMk (h.measurable t)

theorem continuous (w : Ω) : Continuous (fun t => Y t w) := by
  obtain ⟨L,hL,hb⟩ := h.incr
  apply LipschitzWith.continuous (K := ⟨L,hL⟩)
  refine LipschitzWith.of_dist_le_mul fun t s => ?_
  rw [dist_eq_norm,Real.dist_eq]
  rcases le_total s t with hl|hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact hb _ _ hl w
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl),norm_sub_rev]
  exact hb _ _ hl w

theorem linear (A : (ι → ℝ) →L[ℝ] (κ → ℝ)) (W : S → (κ → ℝ) → κ → ℝ)
    (he : ∀ᵐ w ∂μ, ∀ t, A (V (X t w) (Y t w)) = W (X t w) (A (Y t w))) :
    Driven g (fun t w => A (Y t w)) W where
  adapted t := A.continuous.measurable.comp (h.adapted t)
  stationary t := by
    let F (z : S × (ι → ℝ)) := (z.1,A z.2)
    have hm : Measurable F := measurable_fst.prodMk
      (A.continuous.measurable.comp measurable_snd)
    have eq := congrArg (Measure.map F) (h.stationary t)
    rw [Measure.map_map hm (h.pair t),Measure.map_map hm (h.pair 0)] at eq
    exact eq
  bounded := by
    obtain ⟨C,hC,hb⟩ := h.bounded
    exact ⟨‖A‖*C,by positivity,fun t w =>
      (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb t w) (norm_nonneg _))⟩
  incr := by
    obtain ⟨L,hL,hb⟩ := h.incr
    refine ⟨‖A‖*L,by positivity,fun s t hl w => ?_⟩
    rw [← map_sub,mul_assoc]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb s t hl w) (norm_nonneg _))
  right := by
    filter_upwards [h.right,he] with w hw he' s
    rw [← he' s]
    exact A.hasFDerivAt.comp_hasDerivWithinAt _ (hw s)

end Driven
end Kawasaki.JumpSystem
