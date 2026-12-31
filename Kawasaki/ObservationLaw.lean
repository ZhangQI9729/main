import Kawasaki.TraceObservation

/-! Link the countable observations to the independent joint input
already constructed by the conservative-noise theorem. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
variable {W W' : Type} [m : MeasurableSpace W] [m' : MeasurableSpace W']
    {P : Measure W} {P' : Measure W'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Y : FieldVersions H W} {Y' : FieldVersions H W'} {U V U' V' : WickMap H}
    {T M d : ℝ} {φ : ℕ → ℕ} {r : ℕ}

variable (ht : 0 ≤ T)
open RealMode
variable {z : ℕ → Window T}

variable {N : Probe → ℝ → W → ℝ}

def takeInput (a d : ℝ) (z : ℕ → Window T) (w : OU.Input) : Observations :=
  (w.1,fun i n => OU.driver a d i (w.2 i) (z n))

theorem takeInput_meas (a d : ℝ) (z : ℕ → Window T) : Measurable (takeInput a d z) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun n =>
    measurable_const.mul ((measurable_pi_apply (z n).val.toNNReal).comp
      ((measurable_pi_apply i).comp measurable_snd)))

variable [MeasurableSpace (Paths H T)] [BorelSpace (Paths H T)]

omit [IsProbabilityMeasure P] in
theorem observed_law (h : FieldSolution P Y M a d ν A χ U V)
    (ha : 0 < a) (hd : 0 < d) (hc : χ ≠ 0)
    (he : Converges P Y U V T (wickScale a d ν) φ)
    (hN : ProbeMartingales P Y.history a d N)
    (hm : ∀ p, ∀ᵐ w ∂P, ∀ r, 0 ≤ r → N p r w = fieldMP Y V ν A χ p r w)
    (z : ℕ → Window T) :
    (P.map (sample T Y)).map (observations ht H (wickScale a d ν) ν A χ φ z) =
      (P.map (OU.input Y N a d)).map (takeInput a d z) := by
  rw [Measure.map_map (observation_meas ht _ _ _ _ _ _) (sample_meas ht Y),
    Measure.map_map (takeInput_meas a d z) (OU.input_meas hN ha hd)]
  apply Measure.map_congr
  filter_upwards [trace_regular h hc ht he,ae_all_iff.mpr (fun i => hm (probe i))] with w hw hn
  refine Prod.ext ?_ (funext fun i => funext fun n => ?_)
  · change coeff H roughOrder (extend ht (sample T Y w) 0) = Y.initial w
    rw [sample_on ht Y w (left_mem_Icc.mpr ht),trace_coeff Y w le_rfl zero_lt_one]
    rfl
  change obs ν A χ i (extend ht (sample T Y w))
    (values ht (wickScale a d ν) φ 3 (sample T Y w)) (z n) =
      OU.driver a d i (OU.noises N a d w i) (z n)
  rw [OU.driver_eq _ ha hd _ _ (z n).property.1,hn i _ (z n).property.1,
    obs_on ht hw (fun _ hr => sample_on ht Y w hr) ν A χ i (z n).property,obs_trace]

include ht in
theorem sample_law (h : FieldSolution P Y M a d ν A χ U V)
    (h' : FieldSolution P' Y' M a d ν A χ U' V') (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) (hc : χ ≠ 0) (h0 : P.map Y.initial = P'.map Y'.initial)
    (hz : DenseRange z) : P.map (sample T Y) = P'.map (sample T Y') := by
  obtain ⟨N,hN,hm⟩ := h.martingales
  obtain ⟨N',hN',hm'⟩ := h'.martingales
  obtain ⟨φ,hφ,he,he'⟩ := common_wick h h' hc ht
  apply recover_law (valid_meas ht M (wickScale a d ν) φ)
    (observation_meas ht _ ν A χ _ z) (observation_injective ht hν hφ hz)
    (valid_full ht h hc he) (valid_full ht h' hc he')
  rw [observed_law ht h ha hd hc he hN hm,observed_law ht h' ha hd hc he' hN' hm',
    OU.input_law hN hN' ha hd h0]

open TopologicalSpace in
theorem critical_unique (H : Cutoff ρ) (M A : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) (hc : χ ≠ 0) : UniqueFieldLaw H M a d ν A χ := by
  intro W W' m m' P P' hp hp' Y Y' U V U' V' h h' hz T hT
  haveI : Nonempty (Window T) := ⟨⟨0,le_rfl,hT⟩⟩
  letI : MeasurableSpace (Paths H T) := borel _
  letI : BorelSpace (Paths H T) := ⟨rfl⟩
  have he := sample_law hT h h' ha hd hν hc hz (denseRange_denseSeq _)
  have hs := congrArg (Measure.map DPath.ofContinuous) he
  rw [Measure.map_map DPath.continuous_ofContinuous.measurable (sample_meas hT Y),
    Measure.map_map DPath.continuous_ofContinuous.measurable (sample_meas hT Y')] at hs
  exact FieldVersions.same_path rough_pos zero_lt_one hT (Y := Y) (Y' := Y') hs

end Kawasaki.Comparison

