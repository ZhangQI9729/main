import Kawasaki.ConvolutionNoiseLaw

/-! Changing the constant mode leaves the mean-zero energy trajectory unchanged. -/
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

omit [MeasurableSpace Ω] in
theorem viewPath_eq {U V : Paths H T} {N : ℝ}
    {F : Window T → RealMode → ℝ}
    (hu : ∀ t, data (U t) = assemble M (F t))
    (hv : ∀ t, data (V t) = assemble N (F t)) :
    viewPath U = viewPath V := by
  ext1 t
  apply amplitudes_inj
  funext i
  change √(rate i)*loc (U t) i = √(rate i)*loc (V t) i
  rw [← loc_mode,← loc_mode]
  change read (data _) _ = read (data _) _
  rw [hu,hv,read_assemble,read_assemble]

omit [IsProbabilityMeasure P] in
theorem StationaryConvolution.centered (h : StationaryConvolution P B a d hν X)
    (hb : TwoSided P B) (ht : 0 < T) (M : ℝ)
    (hz : ∀ t, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val))
    (hy : ∀ᵐ w ∂P, ∀ t, coeff H roughOrder (Y w 0 t) = Z w t) :
    ∀ᵐ w ∂P, LinearReference ht.le H M ν (noisePath ht.le (scaled B a d) w)
      (viewPath (Y w 0)) := by
  obtain ⟨F,_,hf,hg⟩ := h.wick M T ht
  obtain ⟨V,hv⟩ := hg H (1/8) (by norm_num) (by norm_num)
  have hz' : ∀ t, ∀ᵐ w ∂P, Z w t = assemble ((0:ℝ):ℂ) (X w t.val) := by simpa using hz
  filter_upwards [hb.ref ht.le h.increments hf hv.first,hy,hv.first,
    h.increments.simultaneous hb ht.le hz',h.increments.simultaneous hb ht.le hf]
    with w hw h₁ h₂ h₃ h₄
  rwa [viewPath_eq (M := 0) (N := M)
    (F := fun t i => drivenMode B a d ν X w i t.val)
    (U := Y w 0) (V := V w 0)
    (fun t => (h₁ t).trans (h₃ t)) (fun t => (h₂ t).trans (h₄ t))]

end Kawasaki.Convolution

