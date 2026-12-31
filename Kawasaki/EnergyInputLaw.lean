import Kawasaki.EnergyDecoder

/-! The reconstructed trajectory has the full joint law of the
stationary solution, with a product law for the initial state and noise. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {F L : W × ℝ → Rough H} {B : RealMode → ℝ → W → ℝ}

theorem usable_sample (ht : 0 ≤ T) (h : WindowSolution P 𝓕 Y M a d ν A χ T F L)
    (he : Prepared P Y F L T (wickScale a d ν) χ φ)
    (hr : ∀ᵐ w ∂P, Ready M (wickScale a d ν) χ T φ (trace Y w) (cubeChoice χ L w)) :
    ∀ᵐ w ∂P, sample T Y w ∈ usable ht H M (wickScale a d ν) χ φ := by
  have ha : ∀ᵐ w ∂P, selectedCube ht (wickScale a d ν) χ φ (sample T Y w) =ᵐ[timeLaw T]
      cubeChoice χ L w := by
    by_cases hc : χ = 0
    · simp [selectedCube,cubeChoice,hc]
    filter_upwards [he hc] with w hw
    rw [selectedCube,cubeChoice,if_neg hc,if_neg hc]
    exact (realize ht hw (fun _ ht' => sample_on ht Y w ht')).2
  filter_upwards [h.full ht he,hr,ha] with w hw hw' ha'
  have hu := hw'.congr (fun _ ht' => sample_on ht Y w ht') (extend_cont _ _) ha'
  exact ⟨hw,hu.sq,hu.res⟩

theorem input_sample (ht : 0 ≤ T) (he : Prepared P Y F L T (wickScale a d ν) χ φ)
    (hd : DrivenBy P Y L ν A χ T B) :
    ∀ᵐ w ∂P, input ht (wickScale a d ν) ν A χ φ (sample T Y w) =
      (state (Y.initial w),noisePath ht B w) := by
  filter_upwards [WindowSolution.reads ht he,hd] with w hw hd'
  have hr : readWindow ht H (wickScale a d ν) ν A χ φ (sample T Y w) =
      DiagonalBracket.paths T B w :=
    funext fun i => funext fun t => (hw i t).trans (hd' _ _ t.property).symm
  refine Prod.ext ?_ (congrArg (collectNoise ht) hr)
  change state (data (extend ht (sample T Y w) 0)) = state (Y.initial w)
  rw [sample_on ht _ _ (left_mem_Icc.mpr ht)]
  exact congrArg state (trace_coeff _ _ le_rfl zero_lt_one)

theorem noise_product [IsProbabilityMeasure P] (ht : 0 ≤ T)
    {q : RealMode → ℝ} (hb : DiagonalBracket P 𝓕 T B q)
    (hs : Measurable[𝓕 0] Y.initial) :
    P.map (fun w => (state (Y.initial w),noisePath ht B w)) =
      (P.map (state ∘ Y.initial)).prod (P.map (noisePath ht B)) := by
  have h := (hb.independent_initial (state_meas.comp hs)).comp measurable_id
    (collectNoise_meas ht)
  exact (indepFun_iff_map_prod_eq_prod_map_map
    (state_meas.comp (hs.mono (𝓕.le _) le_rfl)).aemeasurable
    (noisePath_meas ht hb).aemeasurable).mp h

theorem legal_full [IsProbabilityMeasure P] (ht : 0 ≤ T) (hn : 0 < ν) (hφ : StrictMono φ)
    (h : WindowSolution P 𝓕 Y M a d ν A χ T F L)
    (he : Prepared P Y F L T (wickScale a d ν) χ φ)
    (hr : ∀ᵐ w ∂P, Ready M (wickScale a d ν) χ T φ (trace Y w) (cubeChoice χ L w))
    {q : RealMode → ℝ} (hb : DiagonalBracket P 𝓕 T B q) (hd : DrivenBy P Y L ν A χ T B) :
    ∀ᵐ key ∂(P.map (state ∘ Y.initial)).prod (P.map (noisePath ht B)),
      key ∈ legal ht H M (wickScale a d ν) ν A χ φ := by
  rw [← noise_product ht hb h.start]
  have hm := (state_meas.comp (h.start.mono (𝓕.le _) le_rfl)).prodMk (noisePath_meas ht hb)
  apply (ae_map_iff hm.aemeasurable (legal_meas _ _ _ _ _ _ hn hφ)).mpr
  filter_upwards [input_sample ht he hd,usable_sample ht h he hr] with w hw hp
  exact ⟨_,hp,hw⟩

end Kawasaki.Energy

