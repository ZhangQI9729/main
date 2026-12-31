import Kawasaki.ConvolutionWindowLaw

/-! Exact transfer of the variance normalization to the continuous path space. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : RealMode → ℝ → Ω → ℝ}
  {W : Type} [m : MeasurableSpace W] {Q : Measure W} [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ m} {G : RealMode → ℝ → W → ℝ}
open Energy RealMode

def arrayNoise (ht : 0 ≤ T) (a d : ℝ) (y : RealMode × Window T → ℝ) :=
  collectNoise ht (fun i t => OU.amplitude a d i * y (i,t))

theorem arrayNoise_meas (ht : 0 ≤ T) (a d : ℝ) : Measurable (arrayNoise ht a d) :=
  (collectNoise_meas ht).comp (measurable_pi_lambda _ fun i =>
    measurable_pi_lambda _ fun t => measurable_const.mul (measurable_pi_apply (i,t)))

omit [IsProbabilityMeasure P] in
theorem TwoSided.noise_meas (hb : TwoSided P B) (ht : 0 ≤ T) (a d : ℝ) :
    Measurable (noisePath ht (scaled B a d)) :=
  (arrayNoise_meas ht a d).comp (hb.array_meas T)

theorem TwoSided.noise_law (hb : TwoSided P B) (ha : 0 < a) (hd : 0 < d)
    (ht : 0 ≤ T) {μ : Measure (Noise T)} (hw : Wiener T (1/(a*d^2)) μ) :
    P.map (noisePath ht (scaled B a d)) = μ := by
  obtain ⟨W,m,Q,hQ,𝓕,G,_,hg,rfl⟩ := hw
  let c i := (OU.amplitude a d i)⁻¹
  let R (i : RealMode) := c i • G i
  have hr : DiagonalBracket Q 𝓕 T R (fun _ => 1) := by
    have he : (fun i => c i ^ 2 * (1/(a*d^2) * rate i)) = fun _ => 1 := by
      funext i
      rw [← OU.amplitude_sq ha hd,← mul_pow,show c i * OU.amplitude a d i = 1
        from inv_mul_cancel₀ (OU.amplitude_pos ha hd i).ne',one_pow]
    rw [← he]
    exact hg.scale c
  have h := congrArg (Measure.map (arrayNoise ht a d)) (hb.array_law ht hr)
  rw [Measure.map_map (arrayNoise_meas ht a d) (hb.array_meas T),
    Measure.map_map (arrayNoise_meas ht a d) (bracket_array_meas hr)] at h
  refine h.trans (congrArg (Measure.map · Q) ?_)
  funext w
  dsimp only [Function.comp_apply,arrayNoise,noisePath]
  apply congrArg (collectNoise ht)
  funext i t
  change OU.amplitude a d i * ((OU.amplitude a d i)⁻¹ * G i t w) = G i t w
  rw [← mul_assoc,mul_inv_cancel₀ (OU.amplitude_pos ha hd i).ne',one_mul]

end Kawasaki.Convolution

