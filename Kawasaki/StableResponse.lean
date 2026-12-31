import Kawasaki.StableVariance

/-! The stochastic part of the solution has independent coordinates,
with the exact OU variance at any time. -/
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

def responseAt (N : Probe → ℝ → W → ℝ) (a d ν A t : ℝ) (i : RealMode) (w : W) :=
  response a d ν A t i (noises N a d w i)

variable (ha : 0 < a) (hd : 0 < d)
    (hN : ProbeMartingales P Y.history a d N)
    (he : ∀ p, ∀ᵐ w ∂P, ∀ r, 0 ≤ r → N p r w = fieldMP Y V ν A 0 p r w)
include ha hd

include hN in
omit [IsProbabilityMeasure P] in
theorem responseAt_meas (ν A t : ℝ) (i : RealMode) :
    Measurable (responseAt N a d ν A t i) :=
  (response_meas _ _ _ _ _ _).comp ((measurable_pi_apply _).comp (noise_meas hN ha hd))

include hN in
theorem responseAt_independent (ν A t : ℝ) :
    iIndepFun (responseAt N a d ν A t) P :=
  (hN.fourier ha hd).independent.comp (response a d ν A t) (response_meas a d ν A t)

include he in
omit [IsProbabilityMeasure P] in
theorem responseAt_eq :
    ∀ᵐ w ∂P, ∀ i t, 0 ≤ t → responseAt N a d ν A t i w =
      modePath Y i w t - kernel (damping ν A i) t 0 * modePath Y i w 0 := by
  filter_upwards [mode_equation ha hd he] with w hw i t ht
  exact ((hw i t).recover (mode_cont Y i w) ⟨ht,le_rfl⟩).limUnder_eq

include hN he in
theorem responseAt_transform (ht : 0 ≤ t) (i : RealMode) :
    Transform P (responseAt N a d ν A t i) (incrementVar a d ν A t i) := by
  have hb := hN.bracket t ht (RealMode.probe i) (RealMode.probe i)
  rw [RealMode.energy,if_pos rfl] at hb
  apply convolution_law hb ht (damping ν A i)
  filter_upwards [responseAt_eq ha hd he,he (RealMode.probe i)] with w hw hg
  rw [hw i t ht]
  have hu : Equation (modePath Y i w) (fun r => N (RealMode.probe i) r w) (damping ν A i) t :=
    fun _ hr => (hg _ hr.1).trans (mode_mp _ _ _ _ _ _ _)
  exact hu.recover (mode_cont Y i w) ⟨ht,le_rfl⟩

include hN he in
theorem responseAt_law (ht : 0 ≤ t) (i : RealMode) :
    P.map (responseAt N a d ν A t i) = gaussianReal 0 (incrementVar a d ν A t i).toNNReal :=
  (responseAt_transform ha hd hN he ht i).law (responseAt_meas ha hd hN _ _ _ _)
    (incrementVar_nonneg ha hd ht _ _ _)

end OU
end Kawasaki
