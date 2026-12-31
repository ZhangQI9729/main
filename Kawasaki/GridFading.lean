import Kawasaki.GridMoments

open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Chaos
variable {ι ι' : Type} {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
  {l : Filter ι} {l' : Filter ι'} {P : ∀ i, Measure (Ω i)}
  {N : ι → ℕ} {f g : ∀ i, Ω i → Grid (N i) → ℝ} {x : ι → ℝ} {k : ι' → ι}
  {s t γ : ℝ} {ρ : Plane → ℝ}

namespace GridFade

theorem bounded (h : GridFade l P ρ s f) : GridMom l P ρ s f := Fading.moments h

theorem congr (h : GridFade l P ρ s f) (he : ∀ᶠ i in l, ∀ᵐ w ∂P i, g i w = f i w) :
    GridFade l P ρ s g :=
  Fading.mono h (he.mono fun _ hi => hi.mono fun _ hw => by rw [hw])

theorem add (h : GridFade l P ρ s f) (k : GridFade l P ρ s g) :
    GridFade l P ρ s (fun i w => f i w + g i w) := by
  apply (Fading.add h k).mono
  refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  exact (gn_add _ _ _ _).trans (le_abs_self _)

theorem sub (h : GridFade l P ρ s f) (k : GridFade l P ρ s g) :
    GridFade l P ρ s (fun i w => f i w - g i w) := by
  apply (Fading.add h k).mono
  refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  exact (gn_sub _ _ _ _).trans (le_abs_self _)

theorem scale (h : GridFade l P ρ s f) (hx : Moments l P (fun i _ => x i)) :
    GridFade l P ρ s (fun i w a => x i * f i w a) := by
  apply (Fading.mul h hx.abs).mono
  refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  rw [mul_comm (gn _ _ _)]
  exact (gn_scale _ _ _ _).trans (le_abs_self _)

variable [∀ i, IsProbabilityMeasure (P i)]

theorem mul_const (h : GridFade l P ρ s f) (t : ℝ) :
    GridFade l P ρ s (fun i w a => t * f i w a) := h.scale (Moments.const t)

omit [∀ i, IsProbabilityMeasure (P i)] in
theorem scalar (h : GridMom l P ρ s f) (hx : Fading l P (fun i _ => x i)) :
    GridFade l P ρ s (fun i w a => x i * f i w a) := by
  apply (hx.abs.mul h).mono
  refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  exact (gn_scale _ _ _ _).trans (le_abs_self _)

theorem of_ext (H : Cutoff ρ)
    (h : Fading l P (fun i w => ‖extendField H s (f i w)‖)) : GridFade l P ρ s f := by
  apply (h.mul (Moments.const (6*64^|s|))).mono
  refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  rw [mul_comm ‖_‖]
  exact (gn_ext H _ _).trans (le_abs_self _)

theorem ext (h : GridFade l P ρ (-(s/2)) f) (H : Cutoff ρ) (hs : 0 < s)
    (hN : Tendsto N l atTop) :
    Fading l P (fun i w => ‖extendField H (-s) (f i w)‖) := by
  obtain ⟨A,_,he⟩ := ext_gn H hs
  apply (Fading.mul h (Moments.const A)).mono
  filter_upwards [hN.eventually (eventually_ge_atTop 16)] with i hi
  refine ae_of_all _ fun w => ?_
  rw [abs_norm]
  rw [mul_comm (gn _ _ _)]
  exact (he _ hi _).trans (le_abs_self _)

theorem product (h : GridFade l P ρ γ f) (k : GridMom l P ρ (-s) g)
    (H : Cutoff ρ) (hs : 0 < s) (ht : s < γ) (hN : Tendsto N l atTop) :
    GridFade l P ρ (-s) (fun i w => f i w * g i w) := by
  obtain ⟨A,_,he⟩ := H.grid_multiply hs ht
  apply ((Fading.mul h (Moments.const A)).mul k).mono
  filter_upwards [hN.eventually (eventually_ge_atTop 16)] with i hi
  refine ae_of_all _ fun w => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  have hu : cx (f i w * g i w) = cx (f i w) * cx (g i w) := by funext a; simp [cx]
  rw [mul_comm (gn _ _ _) A,gn,hu]
  exact (he _ hi _ _).trans (le_abs_self _)

theorem algebra (h : GridFade l P ρ γ f) (k : GridMom l P ρ γ g)
    (H : Cutoff ρ) (ht : 0 < γ) (hN : Tendsto N l atTop) :
    GridFade l P ρ γ (fun i w => f i w * g i w) := by
  obtain ⟨A,_,he⟩ := H.grid_algebra ht
  apply ((Fading.mul h (Moments.const A)).mul k).mono
  filter_upwards [hN.eventually (eventually_ge_atTop 16)] with i hi
  refine ae_of_all _ fun w => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  have hu : cx (f i w * g i w) = cx (f i w) * cx (g i w) := by funext a; simp [cx]
  rw [mul_comm (gn _ _ _) A,gn,hu]
  exact (he _ hi _ _).trans (le_abs_self _)

theorem product_right (h : GridMom l P ρ γ f) (k : GridFade l P ρ (-s) g)
    (H : Cutoff ρ) (hs : 0 < s) (ht : s < γ) (hN : Tendsto N l atTop) :
    GridFade l P ρ (-s) (fun i w => f i w * g i w) := by
  obtain ⟨A,_,he⟩ := H.grid_multiply hs ht
  apply (Fading.mul k ((Moments.const A).mul h)).mono
  filter_upwards [hN.eventually (eventually_ge_atTop 16)] with i hi
  refine ae_of_all _ fun w => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  have hu : cx (f i w * g i w) = cx (f i w) * cx (g i w) := by funext a; simp [cx]
  rw [mul_comm (gn _ _ _),gn,hu]
  exact (he _ hi _ _).trans (le_abs_self _)

end GridFade
end Kawasaki.Auxiliary
