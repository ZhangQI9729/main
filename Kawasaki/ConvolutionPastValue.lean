import Kawasaki.ConvolutionCausal

/-! One nonanticipating Borel construction of the stationary convolution works for every two-sided input law. -/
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
variable {F : ℝ → Sample → RealMode → ℝ} {u : ℝ}
open Finset hiding Ioc Icc Ioo Iic Ioi

theorem causal_field (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) :
    ∃ F : ℝ → Sample → RealMode → ℝ, (∀ t, Measurable (F t)) ∧
      (∀ t z, F t z = F t (through t z)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {B : RealMode → ℝ → Ω → ℝ}, TwoSided P B → StationaryConvolution P B a d hν (field F B) := by
  obtain ⟨S,⟨η⟩⟩ := NormalCoordinates.exists_isonormal SpaceTime
  obtain ⟨B₀,h₀,hη⟩ := cylindrical η ha hd
  obtain ⟨F,hf,hc⟩ := hη.causal ha hd hν
  refine ⟨F,hf.measurable,hc,?_⟩
  intro Ω _ P _ B hb
  have h : JointLaw P (field F B) η a d hν := ⟨hf.field_meas hb,hf.law h₀ hb⟩
  refine ⟨h.measurable,hf.ito h₀ hη ha hd hb,h.stationary ha hd,h.marginal ha hd,h.variance ha hd,?_,?_⟩
  · intro s hs
    obtain ⟨_,H⟩ := smooth_cutoff_exists
    obtain ⟨Y,hy⟩ := h.spatial ha hd H hs
    exact ⟨Y,hy,h.trace ha hd hy,fun _ _ hut => hy.interval_modes hν hut,hy.convergence hν⟩
  intro M T hT
  obtain ⟨Z,hm,hz⟩ := h.path ha hd M hT
  exact ⟨Z,hm,hz,fun H _ hs hs' => h.limits ha hd hT hz hm H hs hs'⟩

omit [MeasurableSpace Ω] in
theorem before_value {W : Type} {R : RealMode → ℝ → W → ℝ}
    (hc : ∀ t z, F t z = F t (through t z))
    {w : Ω} {v : W} (he : ∀ i t, t ≤ 0 → B i t w = R i t v) :
    field F B w 0 = field F R v 0 := by
  unfold field
  rw [hc 0 (record B w),hc 0 (record R v)]
  exact congrArg (F 0) (funext fun j => he j.1 _ (min_le_right _ _))

end Kawasaki.Convolution

