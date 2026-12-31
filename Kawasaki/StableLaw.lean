import Kawasaki.StableJoint
import Kawasaki.PathConvergence
import Kawasaki.FourierPaths

/-! §2 p:unique(ii) on the path spaces used in the limit theorem.
Countably sampled Fourier coordinates separate continuous paths. -/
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
open TopologicalSpace
open ProbeMartingales
variable {W' : Type} [m' : MeasurableSpace W'] {R : Measure W'} [IsProbabilityMeasure R]
    {Y' : FieldVersions H W'} {U' V' : WickMap H} {N' : Probe → ℝ → W' → ℝ}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure R] in
theorem path_law (hT : 0 ≤ T) (h : P.map (spectra Y) = R.map (spectra Y')) :
    P.map (Y.path zero_lt_one T) = R.map (Y'.path zero_lt_one T) := by
  let E := Little H (-1)
  haveI : Nonempty (Window T) := ⟨⟨0,le_rfl,hT⟩⟩
  letI : MeasurableSpace C(Window T,E) := borel _
  letI : BorelSpace C(Window T,E) := ⟨rfl⟩
  let r := denseSeq (Window T)
  have hd := path_fourier_embedding H (-1) (denseRange_denseSeq (Window T))
  let F (z : ℝ≥0 → Spectrum) (j : ℕ × Frequency) :=
    z ⟨(r j.1).val,(r j.1).property.1⟩ j.2
  have hf : Measurable F := measurable_pi_lambda _ fun j =>
    (measurable_pi_apply j.2).comp (measurable_pi_apply _)
  let L := windowPath (Y.field zero_lt_one) (Y.continuous zero_lt_one) id continuous_id
    (T := T) (fun _ hu => hu.1)
  let L' := windowPath (Y'.field zero_lt_one) (Y'.continuous zero_lt_one) id continuous_id
    (T := T) (fun _ hu => hu.1)
  have hm : Measurable L := hd.measurable_comp_iff.mp (hf.comp (spectra_meas Y))
  have hm' : Measurable L' := hd.measurable_comp_iff.mp (hf.comp (spectra_meas Y'))
  have he : P.map L = R.map L' := by
    apply hd.map_injective
    rw [Measure.map_map hd.measurable hm,Measure.map_map hd.measurable hm']
    have eq := congrArg (Measure.map F) h
    rw [Measure.map_map hf (spectra_meas Y),Measure.map_map hf (spectra_meas Y')] at eq
    exact eq
  have eq := congrArg (Measure.map DPath.ofContinuous) he
  rw [Measure.map_map DPath.continuous_ofContinuous.measurable hm,
    Measure.map_map DPath.continuous_ofContinuous.measurable hm'] at eq
  exact eq

theorem unique_law (H : Cutoff ρ) (m₀ ν A : ℝ) (ha : 0 < a) (hd : 0 < d) :
    UniqueFieldLaw H m₀ a d ν A 0 := by
  intro W W' m m' P R hp hr Y Y' U V U' V' h g h0 T hT
  obtain ⟨N,hN,he⟩ := h.martingales
  obtain ⟨N',hN',he'⟩ := g.martingales
  have hl := joint_law h g ha hd hN hN' he he' h0
  have eq := congrArg (Measure.map Prod.fst) hl
  have hm : Measurable (joint Y N a d) := (spectra_meas Y).prodMk (noise_meas hN ha hd)
  have hm' : Measurable (joint Y' N' a d) := (spectra_meas Y').prodMk (noise_meas hN' ha hd)
  rw [Measure.map_map measurable_fst hm,Measure.map_map measurable_fst hm'] at eq
  exact path_law hT eq

end OU
end Kawasaki
