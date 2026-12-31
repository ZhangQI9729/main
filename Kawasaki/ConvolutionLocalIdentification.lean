import Kawasaki.ConvolutionShiftMeasurable

/-! On positive time intervals the smooth cubic cutoffs converge uniformly in probability to the translated OU cube. -/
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

def LocalCube (P : Measure Ω) (τ : Ω → W) (S : FieldVersions H W)
    (J₃ : W × ℝ → Rough H) (T D : ℝ) (hs : 0 < δ) (hk : 0 < κ) (hk' : κ < 1/2)
    (Z : Ω → C(Window T,Spectrum)) (V : Ω → Fin 3 → C(Window T,Little H (-κ))) :=
  ∃ U : Ω → C(Icc δ T,Little H (1/2)), AEStronglyMeasurable U P ∧
    (∀ᵐ w ∂P, modePath H (1/2) (U w) + (Z w).comp (embedTime hs T) = localSample hs T S (τ w)) ∧
    let F := fun w => pathTranslate H (mixed_rule hk hk').choose_spec 3 (U w)
      (fun i => (extendTriple H κ D (V w) i).comp (embedTime hs T))
    TendstoInMeasure P (fun R w => pathPowerAt H (-κ) D 3 false R
      (localSample hs T S (τ w))) atTop F ∧
    ∀ᵐ w ∂P, ∀ᵐ t ∂timeLaw T, ∀ ht : t ∈ Icc δ T,
      data (J₃ (τ w,t)) = coeff H (-κ) (F w ⟨t,ht⟩)

theorem ReductionOn.cubic (h : ReductionOn P τ S J₃ B ht M a d ν A χ φ Z Y V)
    (hm : Measurable τ) (hs : 0 < δ) (hk : 0 < κ) (hk' : κ < 1/2) :
    LocalCube P τ S J₃ T (wickScale a d ν) hs hk hk' Z V := by
  classical
  let D := wickScale a d ν
  let g (w : Ω) (v : C(Icc δ T,Little H (1/2))) :=
    modePath H (1/2) v + (Z w).comp (embedTime hs T) = localSample hs T S (τ w) ∧
    (∀ t, RealSpectrum (coeff H (1/2) (v t))) ∧
    ∀ᵐ t ∂timeLaw T, ∀ ht : t ∈ Icc δ T, data (J₃ (τ w,t)) =
      coeff H (-κ) (pathTranslate H (mixed_rule hk hk').choose_spec 3 v
        (fun i => (extendTriple H κ D (V w) i).comp (embedTime hs T)) ⟨t,ht⟩)
  let U (w : Ω) := Classical.epsilon (g w)
  have he : ∀ᵐ w ∂P, g w (U w) := by
    filter_upwards [h.paths,h.strong.real_paths] with w hw hZ
    apply Classical.epsilon_spec
    obtain ⟨v,hv,_,hc⟩ := hw.2.local_cube h.seq hs hk hk'
    rw [hw.1] at hv
    refine ⟨v,ContinuousMap.ext fun t => ?_,fun t => ?_,hc⟩
    · change coeff H (1/2) (v t) + Z w (embedTime hs T t) =
        data (sample T S (τ w) (embedTime hs T t))
      rw [hv,sub_add_cancel]
      exact congrArg data (at_window ht _ (embedTime hs T t))
    rw [hv]
    exact real_sub (hw.2.observed.ready.mass _ (embedTime hs T t).property).2 (hZ _)
  have hl := he.mono fun _ hw => hw.1
  have hu := regular_shift hs ht S hm h.strong.measurable hl
  refine ⟨U,hu,hl,?_,he.mono fun _ hw => hw.2.2⟩
  exact TendstoInMeasure.congr (fun R => hl.mono fun _ hw =>
    congrArg (pathPowerAt H (-κ) D 3 false R) hw) EventuallyEq.rfl
    (h.strong.local_cubic hs hk hk' hu (he.mono fun _ hw => hw.2.1))

end Kawasaki.Convolution

