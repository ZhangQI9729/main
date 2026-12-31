import Kawasaki.RealGridNorm

open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Chaos
variable {ι ι' : Type} {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
  {l : Filter ι} {l' : Filter ι'} {P : ∀ i, Measure (Ω i)}
  {N : ι → ℕ} {f g : ∀ i, Ω i → Grid (N i) → ℝ} {x : ι → ℝ} {k : ι' → ι}
  {s t γ : ℝ} {ρ : Plane → ℝ}

def GridMom (l : Filter ι) (P : ∀ i, Measure (Ω i)) (ρ : Plane → ℝ) (s : ℝ)
    (f : ∀ i, Ω i → Grid (N i) → ℝ) :=
  Moments l P (fun i w => gn ρ s (f i w))

def GridFade (l : Filter ι) (P : ∀ i, Measure (Ω i)) (ρ : Plane → ℝ) (s : ℝ)
    (f : ∀ i, Ω i → Grid (N i) → ℝ) :=
  Fading l P (fun i w => gn ρ s (f i w))

namespace GridMom

theorem congr (h : GridMom l P ρ s f) (he : ∀ᶠ i in l, ∀ᵐ w ∂P i, g i w = f i w) :
    GridMom l P ρ s g :=
  Moments.mono h (he.mono fun _ hi => hi.mono fun _ hw => by rw [hw])

theorem comp (h : GridMom l P ρ s f) (hk : Tendsto k l' l) :
    GridMom (N := fun i => N (k i)) (Ω := fun i => Ω (k i)) l'
      (fun i => P (k i)) ρ s (fun i w => f (k i) w) :=
  Moments.comp (f := fun i w => gn ρ s (f i w)) (k := k) (P := P) h hk

theorem add (h : GridMom l P ρ s f) (k : GridMom l P ρ s g) :
    GridMom l P ρ s (fun i w => f i w + g i w) := by
  apply (Moments.add h k).mono
  refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  exact (gn_add _ _ _ _).trans (le_abs_self _)

theorem sub (h : GridMom l P ρ s f) (k : GridMom l P ρ s g) :
    GridMom l P ρ s (fun i w => f i w - g i w) := by
  apply (Moments.add h k).mono
  refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  exact (gn_sub _ _ _ _).trans (le_abs_self _)

theorem scale (h : GridMom l P ρ s f) (hx : Moments l P (fun i _ => x i)) :
    GridMom l P ρ s (fun i w a => x i * f i w a) := by
  apply (hx.abs.mul h).mono
  refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  exact (gn_scale _ _ _ _).trans (le_abs_self _)

variable [∀ i, IsProbabilityMeasure (P i)]

theorem mul_const (h : GridMom l P ρ s f) (t : ℝ) :
    GridMom l P ρ s (fun i w a => t * f i w a) := h.scale (Moments.const t)

theorem one (H : Cutoff ρ) (s : ℝ) : GridMom l P ρ s (fun i _ => (1 : Grid (N i) → ℝ)) := by
  apply (Moments.const 1).mono
  refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
  rw [abs_of_nonneg (gn_pos _ _ _),abs_one]
  exact gn_one H _ _

theorem of_ext (H : Cutoff ρ)
    (h : Moments l P (fun i w => ‖extendField H s (f i w)‖)) : GridMom l P ρ s f := by
  apply ((Moments.const (6*64^|s|)).mul h).mono
  refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  exact (gn_ext H _ _).trans (le_abs_self _)

theorem ext (h : GridMom l P ρ (-(s/2)) f) (H : Cutoff ρ) (hs : 0 < s)
    (hN : Tendsto N l atTop) :
    Moments l P (fun i w => ‖extendField H (-s) (f i w)‖) := by
  obtain ⟨A,_,he⟩ := ext_gn H hs
  apply ((Moments.const A).mul h).mono
  filter_upwards [hN.eventually (eventually_ge_atTop 16)] with i hi
  refine ae_of_all _ fun w => ?_
  rw [abs_norm]
  exact (he _ hi _).trans (le_abs_self _)

theorem product (h : GridMom l P ρ γ f) (k : GridMom l P ρ (-s) g)
    (H : Cutoff ρ) (hs : 0 < s) (ht : s < γ) (hN : Tendsto N l atTop) :
    GridMom l P ρ (-s) (fun i w => f i w * g i w) := by
  obtain ⟨A,_,he⟩ := H.grid_multiply hs ht
  apply (((Moments.const A).mul h).mul k).mono
  filter_upwards [hN.eventually (eventually_ge_atTop 16)] with i hi
  refine ae_of_all _ fun w => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  have hu : cx (f i w * g i w) = cx (f i w) * cx (g i w) := by funext a; simp [cx]
  rw [gn,hu]
  exact (he _ hi _ _).trans (le_abs_self _)

theorem algebra (h : GridMom l P ρ γ f) (k : GridMom l P ρ γ g)
    (H : Cutoff ρ) (ht : 0 < γ) (hN : Tendsto N l atTop) :
    GridMom l P ρ γ (fun i w => f i w * g i w) := by
  obtain ⟨A,_,he⟩ := H.grid_algebra ht
  apply (((Moments.const A).mul h).mul k).mono
  filter_upwards [hN.eventually (eventually_ge_atTop 16)] with i hi
  refine ae_of_all _ fun w => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  have hu : cx (f i w * g i w) = cx (f i w) * cx (g i w) := by funext a; simp [cx]
  rw [gn,hu]
  exact (he _ hi _ _).trans (le_abs_self _)

end GridMom
end Kawasaki.Auxiliary
