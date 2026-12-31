import Kawasaki.ConvolutionMode
import Kawasaki.WickTimeJoint

/-! Simultaneous path convergence of the three Wick fields and identification at deterministic times. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {Z : Ω → C(Window T,Spectrum)} {m p n : ℕ}
open scoped ComplexConjugate

open Wick

def triple (Z : Ω → C(Window T,Spectrum)) (H : Cutoff ρ) (s D : ℝ) (b : Bool) (j : ℕ)
    (w : Ω) (i : Fin 3) := pathCutoffs H s D (i.val+1) Z b j w

structure Limits (P : Measure Ω) (H : Cutoff ρ) (s M D : ℝ) (Z : Ω → C(Window T,Spectrum))
    (Y : Ω → Fin 3 → C(Window T,Little H (-s))) : Prop where
  measurable : StronglyMeasurable Z
  marginal : Marginals P Z M D
  lp : AllLp P Y
  approximants : ∀ b j, AllLp P (triple Z H s D b j)
  convergence : ∀ b, MomentLimit P (triple Z H s D b) Y
  powers : ∀ i : Fin 3, PathWick P H s D (i.val+1) Z (fun w => Y w i)
  first : ∀ᵐ w ∂P, ∀ t, coeff H (-s) (Y w 0 t) = Z w t
  fixed : ∀ i : Fin 3, ∀ {μ : Measure (Little H (-1))} {X U},
    ReferenceVersion H 1 M D X → MeasurePreserving (coeff H (-1)) μ (reference M D) →
    GaussianWick μ D (i.val+1) U → ∀ t : Window T,
      ∀ᵐ w ∂P, coeff H (-s) (Y w i t) = U (X (Z w t))

theorem limits (hmZ : StronglyMeasurable Z) (hz : Marginals P Z M D)
    (hi : ModeIncrements P Z) (hD : 0 < D) (hT : 0 < T)
    (H : Cutoff ρ) (hs : 0 < s) (hs' : s < 1) :
    ∃ Y, Limits P H s M D Z Y := by
  choose Y he using fun i : Fin 3 => hi.path_wick hmZ hz H hs hs' hD hT
    (show i.val+1 ≤ 4 by omega)
  have hm (b : Bool) (j : ℕ) (i : Fin 3) :=
    pathCutoffs_meas hmZ H s D (i.val+1) b j
  have hy (i) := (he i).measurable
  have hY (i) := (he i).moments
  refine ⟨fun w i => Y i w,hmZ,hz,joint_lp hy hY,fun b j =>
    joint_lp (hm b j) (fun i => (he i).finite b j),?_,he,
    PathWick.first (he 0),fun i _ _ _ hx hc hu t => (he i).fixed hz hs hx hc hu t⟩
  exact fun b => joint_limit (fun i j => hm b j i) hy (fun i j => (he i).finite b j)
    hY (fun i => (he i).convergence b)

theorem Realization.limits (h : Realization ξ a d M hν Z) (ha : 0 < a) (hd : 0 < d)
    (hT : 0 < T) (H : Cutoff ρ) (hs : 0 < s) (hs' : s < 1) :
    ∃ Y, Limits P H s M (wickScale a d ν) Z Y :=
  Convolution.limits h.measurable (h.marginals ha hd) (h.increments ha hd)
    (by unfold wickScale; positivity) hT H hs hs'

end Kawasaki.Convolution

