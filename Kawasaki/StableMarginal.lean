import Kawasaki.StationaryModes

/-! §7 Gaussian branch of the fixed-mean stationary identification.
The probability measure is specified independently by its full product
of centered real modes and the deterministic zero mode. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}
variable {a d ν A χ m₀ : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}
variable {T t s : ℝ}
namespace OU
open ProbeMartingales

def modeLaw (a d ν A : ℝ) : Measure (RealMode → ℝ) :=
  Measure.infinitePi (fun i => gaussianReal 0 (equilibriumVar a d ν A i).toNNReal)

instance modeLaw_prob (a d ν A : ℝ) : IsProbabilityMeasure (modeLaw a d ν A) := by
  unfold modeLaw; infer_instance

theorem assemble_meas (m₀ : ℝ) : Measurable (RealMode.assemble (m₀:ℂ)) :=
  RealMode.assemble_cont.measurable.comp (measurable_const.prodMk measurable_id)

def gaussianField (m₀ a d ν A : ℝ) : ProbabilityMeasure Spectrum :=
  ⟨(modeLaw a d ν A).map (RealMode.assemble (m₀:ℂ)),
    Measure.isProbabilityMeasure_map (assemble_meas m₀).aemeasurable⟩

theorem real_law (h : StationarySolution P Y m₀ a d ν A 0 U V)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hA : A < 4*Real.pi^2*ν) :
    P.map (modeVector Y 0) = modeLaw a d ν A := by
  apply pi_law_ext
  intro S
  rw [Measure.map_map S.measurable_restrict (modeVector_meas _ _),modeLaw,
    Measure.infinitePi_map_restrict]
  exact stationary_modes h ha hd hν hA S

theorem stationary_marginal (H : Cutoff ρ) (m₀ : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) (hA : A < 4*Real.pi^2*ν) :
    StationaryMarginal H m₀ a d ν A 0 (gaussianField m₀ a d ν A) := by
  intro W m P hp Y U V h
  change P.map Y.initial = (modeLaw a d ν A).map (RealMode.assemble (m₀:ℂ))
  rw [← real_law h ha hd hν hA,Measure.map_map (assemble_meas m₀) (modeVector_meas Y 0)]
  apply Measure.map_congr
  filter_upwards [h.mass] with w hw
  have hu := hw 0 le_rfl 1 zero_lt_one
  have he : Y.initial w 0 = m₀ := hu.1
  change Y.initial w = RealMode.assemble (m₀:ℂ) (modeVector Y 0 w)
  rw [← he,show modeVector Y 0 w = RealMode.read (Y.initial w) from funext fun i =>
    initial_eq Y i w,RealMode.assemble_read (show RealSpectrum (Y.initial w) from hu.2)]

end OU
end Kawasaki
