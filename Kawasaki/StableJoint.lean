import Kawasaki.NoiseLaw
import Kawasaki.StableUniqueness

/-! §2 p:unique(ii) for the stable regime. The joint law of the
field and the entire Brownian family is fixed by the initial law. -/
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
variable {W' : Type} [m' : MeasurableSpace W'] {R : Measure W'} [IsProbabilityMeasure R]
    {Y' : FieldVersions H W'} {U' V' : WickMap H} {N' : Probe → ℝ → W' → ℝ}

omit [IsProbabilityMeasure P] in
theorem noise_meas (h : ProbeMartingales P Y.history a d N) (ha : 0 < a) (hd : 0 < d) :
    Measurable (noises N a d) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ ((h.fourier ha hd).measurable i)

omit [IsProbabilityMeasure P] in
theorem input_meas (h : ProbeMartingales P Y.history a d N) (ha : 0 < a) (hd : 0 < d) :
    Measurable (input Y N a d) := Y.initial_meas.prodMk (noise_meas h ha hd)

theorem input_prod (h : ProbeMartingales P Y.history a d N) (ha : 0 < a) (hd : 0 < d) :
    P.map (input Y N a d) = (P.map Y.initial).prod (P.map (noises N a d)) := by
  have hz : Measurable[Y.history 0] Y.initial := by
    rw [FieldVersions.initial,← Y.state_eq zero_lt_one le_rfl]
    exact (coeff_embedding H (-1)).measurable.comp (Y.adapted zero_lt_one 0).measurable
  exact (indepFun_iff_map_prod_eq_prod_map_map Y.initial_meas.aemeasurable
    (noise_meas h ha hd).aemeasurable).mp ((h.fourier ha hd).independent_initial hz)

theorem input_law (h : ProbeMartingales P Y.history a d N)
    (g : ProbeMartingales R Y'.history a d N') (ha : 0 < a) (hd : 0 < d)
    (h0 : P.map Y.initial = R.map Y'.initial) :
    P.map (input Y N a d) = R.map (input Y' N' a d) := by
  have hb : P.map (noises N a d) = R.map (noises N' a d) :=
    (h.fourier ha hd).same_law (g.fourier ha hd)
  rw [input_prod h ha hd,input_prod g ha hd,h0,hb]

def spectra (Y : FieldVersions H W) (w : W) (r : ℝ≥0) :=
  coeff H (-1) (Y.field zero_lt_one r.val w)

theorem spectra_meas (Y : FieldVersions H W) : Measurable (spectra Y) :=
  measurable_pi_lambda _ fun _ => (coeff_embedding H _).measurable.comp (Y.measurable _ _)

def joint (Y : FieldVersions H W) (N : Probe → ℝ → W → ℝ) (a d : ℝ) (w : W) :=
  (spectra Y w,noises N a d w)

def output (a d ν A : ℝ) (z : Input) := (fun r : ℝ≥0 => solve a d ν A r.val z,z.2)

theorem output_meas (a d ν A : ℝ) : Measurable (output a d ν A) :=
  (measurable_pi_lambda _ fun _ => solve_meas _ _ _ _ _).prodMk measurable_snd

omit [IsProbabilityMeasure P] in
theorem push (h : FieldSolution P Y m₀ a d ν A 0 U V) (ha : 0 < a) (hd : 0 < d)
    (hN : ProbeMartingales P Y.history a d N)
    (he : ∀ p, ∀ᵐ w ∂P, ∀ r, 0 ≤ r → N p r w = fieldMP Y V ν A 0 p r w) :
    P.map (joint Y N a d) = (P.map (input Y N a d)).map (output a d ν A) := by
  rw [Measure.map_map (output_meas _ _ _ _) (input_meas hN ha hd)]
  apply Measure.map_congr
  filter_upwards [recover h ha hd he] with w hw
  exact Prod.ext (funext fun t => (hw t.val t.property 1 zero_lt_one).symm) rfl

theorem joint_law (h : FieldSolution P Y m₀ a d ν A 0 U V)
    (g : FieldSolution R Y' m₀ a d ν A 0 U' V') (ha : 0 < a) (hd : 0 < d)
    (hN : ProbeMartingales P Y.history a d N) (hN' : ProbeMartingales R Y'.history a d N')
    (he : ∀ p, ∀ᵐ w ∂P, ∀ r, 0 ≤ r → N p r w = fieldMP Y V ν A 0 p r w)
    (he' : ∀ p, ∀ᵐ w ∂R, ∀ r, 0 ≤ r → N' p r w = fieldMP Y' V' ν A 0 p r w)
    (h0 : P.map Y.initial = R.map Y'.initial) :
    P.map (joint Y N a d) = R.map (joint Y' N' a d) := by
  rw [push h ha hd hN he,push g ha hd hN' he',input_law hN hN' ha hd h0]

end OU
end Kawasaki
