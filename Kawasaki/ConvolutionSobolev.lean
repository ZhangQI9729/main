import Kawasaki.ConvolutionTriplet

/-! Sobolev realization on the original white-noise space, jointly defined at all real times. -/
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

variable {V : Ω → ℝ → RealMode → ℝ} {Y : ℝ → Ω → FourierL2}

structure Spatial (P : Measure Ω) (V : Ω → ℝ → RealMode → ℝ) (s : ℝ)
    (Y : ℝ → Ω → FourierL2) : Prop where
  modes : ∀ t, ∀ᵐ w ∂P, (Y t w : Spectrum) = sobScaled (-s) (assemble 0 (V w t))
  lp : ∀ t, AllLp P (Y t)
  second : ∀ t, (∫ w, ‖Y t w‖^2 ∂P) = ∫ w, ‖Y 0 w‖^2 ∂P

omit [IsProbabilityMeasure P] in
theorem spatial_of_law (hD : 0 < D)
    (hmv : ∀ t, MeasurePreserving (fun w => assemble (0:ℂ) (V w t)) P (Wick.reference 0 D))
    (H : Cutoff ρ) (hs : 0 < s) : ∃ Y, Spatial P V s Y := by
  obtain ⟨X,hx⟩ := Wick.realize_reference H 0 hD (half_pos hs)
  have h : -s < -(s/2) := by linarith
  let f := intoSob H h ∘ X
  have hm : StronglyMeasurable f := (intoSob_cont H h).comp_stronglyMeasurable hx.meas.stronglyMeasurable
  have hl : AllLp (Wick.reference 0 D) f := by
    refine hx.moments.mono hm.aestronglyMeasurable (C := √(sobCost (-s) (-(s/2)))) ?_
    intro z
    apply le_of_sq_le_sq _ (by positivity)
    rw [sobScaled_norm (show (f z : Spectrum) = sobScaled (-s) (coeff H _ (X z)) from rfl),
      mul_pow,Real.sq_sqrt (sobCost_nonneg _ _)]
    exact ((little_bound _ _ _).sobolev H h).2
  let R t w := assemble (0:ℂ) (V w t)
  have hr (t) : MeasurePreserving (R t) P (Wick.reference 0 D) := hmv t
  have he (t) : (∫ w, ‖f (R t w)‖^2 ∂P) =
      ∫ z, ‖f z‖^2 ∂Wick.reference 0 D := by
    rw [← (hr t).map_eq]
    exact (integral_map (hr t).measurable.aemeasurable (hm.norm.pow 2).aestronglyMeasurable).symm
  refine ⟨fun t => f ∘ R t,fun t => ?_,fun t q hq => (hl q hq).comp_measurePreserving (hr t),
    fun t => (he t).trans (he 0).symm⟩
  filter_upwards [(hr t).quasiMeasurePreserving.ae hx.agrees] with w hw
  exact congrArg (sobScaled (-s)) hw

theorem spatial (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν)
    (H : Cutoff ρ) (hs : 0 < s) : ∃ Y, Spatial P (fun w t => process ξ a d hν t w) s Y := by
  refine spatial_of_law (D := wickScale a d ν) (by unfold wickScale; positivity) ?_ H hs
  intro t
  simpa only [Complex.ofReal_zero,Function.comp_def] using spectrum_law ξ ha hd hν 0 t

end Kawasaki.Convolution

