import Kawasaki.CriticalReduction

/-! The law of the joint process follows by reading back the noise
from the drift and the field on each bounded interval. -/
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


variable {N : Probe → ℝ → W → ℝ} {N' : Probe → ℝ → W' → ℝ}

abbrev PairAt := Spectrum × (RealMode → ℝ)

def both (Y : FieldVersions H W) (N : Probe → ℝ → W → ℝ) (a d : ℝ) (w : W)
    (r : ℝ≥0) : PairAt := (OU.spectra Y w r,fun i => OU.noises N a d w i r)

omit [IsProbabilityMeasure P] in
theorem both_meas (h : ProbeMartingales P Y.history a d N) (ha : 0 < a) (hd : 0 < d) :
    Measurable (both Y N a d) :=
  measurable_pi_lambda _ fun r => ((measurable_pi_apply r).comp (OU.spectra_meas Y)).prodMk
    (measurable_pi_lambda _ fun i => (measurable_pi_apply r).comp
      ((measurable_pi_apply i).comp (OU.noise_meas h ha hd)))

def ungroup (x : ℝ≥0 → PairAt) := (fun r => (x r).1,fun i r => (x r).2 i)

theorem ungroup_meas : Measurable ungroup :=
  (measurable_pi_lambda _ fun r => measurable_fst.comp (measurable_pi_apply r)).prodMk
    (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun r =>
      (measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply r)))

section
variable {ι : Type}

def readBoth (H : Cutoff ρ) (a d ν A χ : ℝ) (φ : ℕ → ℕ) (Z : ι → Window T)
    (x : Paths H T) (j : ι) : PairAt :=
  (coeff H roughOrder (extend ht x (Z j)),fun i => (OU.amplitude a d i)⁻¹ *
    obs ν A χ i (extend ht x) (values ht (wickScale a d ν) φ 3 x) (Z j))

variable [MeasurableSpace (Paths H T)] [BorelSpace (Paths H T)]

theorem read_meas (a d ν A χ : ℝ) (φ : ℕ → ℕ) (Z : ι → Window T) :
    Measurable (readBoth ht H a d ν A χ φ Z) := by
  refine measurable_pi_lambda _ fun j => Measurable.prodMk ?_
    (measurable_pi_lambda _ fun i => measurable_const.mul ?_)
  · have hm : Measurable (fun x : Paths H T => extend ht x (Z j)) :=
      (continuous_eval_const _).measurable
    exact (coeff_embedding H _).measurable.comp hm
  exact (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp
    (measurable_snd.comp (observation_meas (H := H) ht (wickScale a d ν) ν A χ φ
      (fun _ => Z j))))

omit [IsProbabilityMeasure P] in
theorem read_law (h : FieldSolution P Y M a d ν A χ U V) (hc : χ ≠ 0)
    (he : Converges P Y U V T (wickScale a d ν) φ)
    (hm : ∀ p, ∀ᵐ w ∂P, ∀ r, 0 ≤ r → N p r w = fieldMP Y V ν A χ p r w)
    (S : Finset ℝ≥0) (Z : S → Window T) (hz : ∀ j, (Z j).val = j.val.val) :
    (P.map (sample T Y)).map (readBoth ht H a d ν A χ φ Z) =
      P.map (S.restrict ∘ both Y N a d) := by
  rw [Measure.map_map (read_meas ht _ _ _ _ _ _ _) (sample_meas ht Y)]
  apply Measure.map_congr
  filter_upwards [trace_regular h hc ht he,ae_all_iff.mpr (fun i => hm (probe i))] with w hw hn
  refine funext fun j => Prod.ext ?_ (funext fun i => ?_)
  · change coeff H roughOrder (extend ht (sample T Y w) (Z j)) =
      coeff H (-1) (Y.field zero_lt_one j.val.val w)
    rw [sample_on ht Y w (Z j).property,trace_coeff Y w (Z j).property.1 zero_lt_one,hz]
  change (OU.amplitude a d i)⁻¹ * obs ν A χ i (extend ht (sample T Y w))
    (values ht (wickScale a d ν) φ 3 (sample T Y w)) (Z j) =
      (OU.amplitude a d i)⁻¹ * N (probe i) j.val.val w
  rw [obs_on ht hw (fun _ hr => sample_on ht Y w hr) ν A χ i (Z j).property,obs_trace,
    ← hn i _ (Z j).property.1,hz]

end

open TopologicalSpace in
theorem joint_law (h : FieldSolution P Y M a d ν A χ U V)
    (h' : FieldSolution P' Y' M a d ν A χ U' V') (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) (hc : χ ≠ 0)
    (hN : ProbeMartingales P Y.history a d N) (hN' : ProbeMartingales P' Y'.history a d N')
    (hm : ∀ p, ∀ᵐ w ∂P, ∀ r, 0 ≤ r → N p r w = fieldMP Y V ν A χ p r w)
    (hm' : ∀ p, ∀ᵐ w ∂P', ∀ r, 0 ≤ r → N' p r w = fieldMP Y' V' ν A χ p r w)
    (h0 : P.map Y.initial = P'.map Y'.initial) :
    P.map (OU.joint Y N a d) = P'.map (OU.joint Y' N' a d) := by
  suffices e : P.map (both Y N a d) = P'.map (both Y' N' a d) by
    have q := congrArg (Measure.map ungroup) e
    rw [Measure.map_map ungroup_meas (both_meas hN ha hd),
      Measure.map_map ungroup_meas (both_meas hN' ha hd)] at q
    exact q
  apply pi_law_ext
  intro S
  obtain ⟨T,hT⟩ := S.exists_le
  have ht := T.property
  haveI : Nonempty (Window T.val) := ⟨⟨0,le_rfl,ht⟩⟩
  letI : MeasurableSpace (Paths H T.val) := borel _
  letI : BorelSpace (Paths H T.val) := ⟨rfl⟩
  let Z (j : S) : Window T.val := ⟨j.val,j.val.property,hT _ j.property⟩
  obtain ⟨φ,_,he,he'⟩ := common_wick h h' hc ht
  rw [Measure.map_map (Finset.measurable_restrict _) (both_meas hN ha hd),
    Measure.map_map (Finset.measurable_restrict _) (both_meas hN' ha hd),
    ← read_law ht h hc he hm S Z (fun _ => rfl),← read_law ht h' hc he' hm' S Z (fun _ => rfl),
    sample_law ht h h' ha hd hν hc h0 (denseRange_denseSeq _)]

end Kawasaki.Comparison
