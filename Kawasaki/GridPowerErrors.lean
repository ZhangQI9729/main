import Kawasaki.RegularCut

/-! Polynomial maps and mixed products preserve the two estimates
needed for passing to the cutoff limit. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Chaos
variable {ι ι' : Type} {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
  {l : Filter ι} {l' : Filter ι'} {P : ∀ i, Measure (Ω i)}
  {N : ι → ℕ} {f g : ∀ i, Ω i → Grid (N i) → ℝ} {x : ι → ℝ} {k : ι' → ι}
  {s t γ : ℝ} {ρ : Plane → ℝ}
variable [∀ i, IsProbabilityMeasure (P i)] {F G : ∀ i, Ω i → Grid (N i) → ℝ}

theorem GridMom.power (h : GridMom l P ρ γ f) (H : Cutoff ρ) (ht : 0 < γ)
    (hN : Tendsto N l atTop) (p : ℕ) :
    GridMom l P ρ γ (fun i w => f i w ^ p) := by
  induction p with
  | zero => simp only [pow_zero]; exact GridMom.one H _
  | succ p ih => simp only [pow_succ]; exact ih.algebra h H ht hN

theorem GridFade.power (h : GridMom l P ρ γ f)
    (k : GridFade l P ρ γ (fun i w => f i w - g i w))
    (H : Cutoff ρ) (ht : 0 < γ) (hN : Tendsto N l atTop) (p : ℕ) :
    GridFade l P ρ γ (fun i w => f i w ^ p - g i w ^ p) := by
  have hg : GridMom l P ρ γ g := (h.sub k.bounded).congr
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => (sub_sub_cancel _ _).symm)
  induction p with
  | zero => simp only [pow_zero,sub_self]; exact GridFade.zero
  | succ p ih =>
    apply ((ih.algebra h H ht hN).add (k.algebra (hg.power H ht hN p) H ht hN)).congr
    refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
    ring

theorem GridFade.difference (h : GridMom l P ρ γ f)
    (k : GridFade l P ρ γ (fun i w => f i w - g i w))
    (hG : GridMom l P ρ (-s) G)
    (he : GridFade l P ρ (-s) (fun i w => F i w - G i w))
    (H : Cutoff ρ) (hs : 0 < s) (ht : s < γ) (hN : Tendsto N l atTop) :
    GridFade l P ρ (-s) (fun i w => f i w * F i w - g i w * G i w) := by
  apply ((GridFade.product_right h he H hs ht hN).add (k.product hG H hs ht hN)).congr
  refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
  ring

end Kawasaki.Auxiliary
