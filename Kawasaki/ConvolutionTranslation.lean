import Kawasaki.ConvolutionRadius
import Kawasaki.RadiusPathTranslation

/-! Translation of the stochastic convolution by any regular random path, without an independence condition. -/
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
variable {Y : Ω → Fin 3 → C(Window T,Little H (-s))}

open TopologicalSpace

omit [IsProbabilityMeasure P] in
theorem Limits.real_paths (h : Limits P H s M D Z Y) :
    ∀ᵐ w ∂P, ∀ t, RealSpectrum (Z w t) := by
  cases isEmpty_or_nonempty (Window T) with
  | inl hI => exact ae_of_all _ fun _ t => isEmptyElim t
  | inr hI =>
    filter_upwards [ae_all_iff.mpr (fun i => h.marginal.real (denseSeq (Window T) i))] with w hw t k
    have hc (k : Frequency) : Continuous (fun t => Z w t k) :=
      (continuous_apply k).comp (Z w).continuous
    exact congrFun ((denseRange_denseSeq _).equalizer (hc (-k)) (continuous_star.comp (hc k))
      (funext fun i => hw i k)) t

omit [IsProbabilityMeasure P] in
theorem Limits.probability (h : Limits P H s M D Z Y) (b : Bool) (j : Fin 3) :
    TendstoInMeasure P (fun R w => pathPowerAt H (-s) D (j.val+1) b R (Z w))
      atTop (fun w => Y w j) := by
  intro ε hε
  apply Chaos.tendsto_of_unitRadii
  intro r hr
  obtain ⟨hf,hl⟩ := (h.powers j).radial b r hr
  exact probability_of_moments hf (h.powers j).moments hl ε hε

def extendTriple (H : Cutoff ρ) (s D : ℝ) (Y : Fin 3 → C(Window T,Little H (-s))) :
    ℕ → C(Window T,Little H (-s))
  | 0 => ContinuousMap.const _ (Chaos.power H (-s) D 0 false 0 0)
  | 1 => Y 0
  | 2 => Y 1
  | _ => Y 2

theorem Limits.shift_cubic (h : Limits P H s M D Z Y) (hs : 0 < s)
    {γ : ℝ} (hg : s < γ) {v : Ω → C(Window T,Little H γ)} (hv : AEStronglyMeasurable v P)
    (hr : ∀ᵐ w ∂P, ∀ t, RealSpectrum (coeff H γ (v w t))) :
    TendstoInMeasure P (fun R w => pathPowerAt H (-s) D 3 false R (modePath H γ (v w) + Z w))
      atTop (fun w => pathTranslate H (mixed_rule hs hg).choose_spec 3 (v w)
        (extendTriple H s D (Y w))) := by
  apply wickshift_path_real H hs hg (W := fun i w => extendTriple H s D (Y w) i)
    hv h.measurable.aestronglyMeasurable
  · filter_upwards [hr,h.real_paths] with w hw hw' t
    exact ⟨hw t,hw' t⟩
  · exact ae_of_all _ fun _ _ => constant_coeff H _ _
  intro i hi hi'
  interval_cases i
  · exact h.probability false 0
  · exact h.probability false 1
  exact h.probability false 2

end Kawasaki.Convolution

