import Kawasaki.ConvolutionReductionOn
import Kawasaki.ConvolutionTranslation

/-! Uniform convergence in probability for a dependent shift, restricted to an interval away from zero. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode JumpSystem
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν} {B : RealMode → ℝ → Ω → ℝ}
  {ρ : Plane → ℝ} {H : Cutoff ρ} {X : Ω → ℝ → RealMode → ℝ}
  {Z : Ω → C(Window T,Spectrum)}
open TopologicalSpace
open Energy Comparison
variable {Y : Ω → Fin 3 → C(Window T,Little H roughOrder)}
  {χ A σ : ℝ} {Q : Measure (Noise T)}
variable {φ ψ : ℕ → ℕ}
variable {κ : ℝ} {V : Ω → Fin 3 → C(Window T,Little H (-κ))}
variable {W : Type} [m : MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℝ m} {G : RealMode → ℝ → W → ℝ} {S : FieldVersions H W} 
  {J₂ J₃ : W × ℝ → Rough H} {τ : Ω → W}
open Wick
variable {ht : 0 ≤ T} {δ : ℝ}
  {U : Ω → C(Icc δ T,Little H (1/2))}

omit [IsProbabilityMeasure P] in
theorem Limits.local_probability (h : Limits P H κ 0 D Z V) (hs : 0 < δ)
    (b : Bool) (j : Fin 3) :
    TendstoInMeasure P (fun R w => pathPowerAt H (-κ) D (j.val+1) b R
      ((Z w).comp (embedTime hs T))) atTop (fun w => (V w j).comp (embedTime hs T)) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_iff_dist.mp (h.probability b j) ε hε) (fun _ => bot_le) ?_
  intro R
  apply measure_mono
  intro w hw
  exact le_trans hw ((ContinuousMap.dist_le dist_nonneg).mpr
    fun t => ((ContinuousMap.dist_le dist_nonneg).mp
      (le_refl (dist (pathPowerAt H (-κ) D (j.val+1) b R (Z w)) (V w j)))) (embedTime hs T t))

theorem Limits.local_cubic (h : Limits P H κ 0 D Z V)
    (hs : 0 < δ) (hk : 0 < κ) (hk' : κ < 1/2)
    (hu : AEStronglyMeasurable U P)
    (hr : ∀ᵐ w ∂P, ∀ t, RealSpectrum (coeff H (1/2) (U w t))) :
    TendstoInMeasure P (fun R w => pathPowerAt H (-κ) D 3 false R
      (modePath H (1/2) (U w) + (Z w).comp (embedTime hs T))) atTop
      (fun w => pathTranslate H (mixed_rule hk hk').choose_spec 3 (U w)
        (fun i => (extendTriple H κ D (V w) i).comp (embedTime hs T))) := by
  apply wickshift_path_real H hk hk'
    (W := fun i w => (extendTriple H κ D (V w) i).comp (embedTime hs T)) hu
    ((ContinuousMap.continuous_precomp (embedTime hs T)).comp_stronglyMeasurable
      h.measurable).aestronglyMeasurable
  · filter_upwards [hr,h.real_paths] with w hw hw' t
    exact ⟨hw t,hw' _⟩
  · exact ae_of_all _ fun _ _ => constant_coeff H _ _
  intro i hi hi'
  interval_cases i
  · exact h.local_probability hs false 0
  · exact h.local_probability hs false 1
  exact h.local_probability hs false 2

end Kawasaki.Convolution

