import Kawasaki.ConvolutionLocalTranslation

/-! Recover measurability in the stronger Hölder space by smoothing the measured Fourier path. -/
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
theorem regular_shift_measurable {F : Ω → C(Icc δ T,Spectrum)}
    (hm : StronglyMeasurable F) (he : ∀ᵐ w ∂P, modePath H (1/2) (U w) = F w) :
    AEStronglyMeasurable U P := by
  let S (n : ℕ) : C(Spectrum, Little H (1/2)) := ⟨_,smooth_cont H _ n⟩
  let f (n : ℕ) (w : Ω) := (S n).comp (F w)
  have hf (n) : StronglyMeasurable (f n) := (S n).continuous_postcomp.comp_stronglyMeasurable hm
  apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable)
  filter_upwards [he] with w hw
  unfold f
  rw [← hw]
  exact smooth_path_limit (U w)

def localSample (hs : 0 < δ) (T : ℝ) (S : FieldVersions H W) (w : W) :=
  (modePath H roughOrder (sample T S w)).comp (embedTime hs T)

theorem localSample_measurable (hs : 0 < δ) (ht : 0 ≤ T) (S : FieldVersions H W) :
    StronglyMeasurable (localSample hs T S) := by
  have he : Continuous (modePath (I := Window T) H roughOrder) :=
    ContinuousMap.continuous_postcomp ⟨_,continuous_pi (coeff_cont H roughOrder)⟩
  exact (ContinuousMap.continuous_precomp (embedTime hs T)).comp_stronglyMeasurable
    (he.comp_stronglyMeasurable (sample_meas ht S).stronglyMeasurable)

omit [IsProbabilityMeasure P] in
theorem regular_shift (hs : 0 < δ) (ht : 0 ≤ T) (S : FieldVersions H W)
    (hm : Measurable τ) (hz : StronglyMeasurable Z)
    (he : ∀ᵐ w ∂P, modePath H (1/2) (U w) + (Z w).comp (embedTime hs T) =
      localSample hs T S (τ w)) : AEStronglyMeasurable U P :=
  regular_shift_measurable (((localSample_measurable hs ht S).comp_measurable hm).sub
    ((ContinuousMap.continuous_precomp (embedTime hs T)).comp_stronglyMeasurable hz))
    (he.mono fun _ hw => eq_sub_iff_add_eq.mpr hw)

end Kawasaki.Convolution

