import Kawasaki.ConvolutionDecay
import Kawasaki.ModeVariance
import Kawasaki.NormalSums

/-! Spatial noise directions in the same two-sided white noise as the martingale formulation. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

open RealMode
variable {f g : ℝ → ℝ}

def driver (a d : ℝ) (i : RealMode) (f : ℝ → ℝ) (z : ℝ × Fin 2 × Torus) :=
  f z.1 * (sigmaStar a d * (-(probe i).gradient z.2))

theorem driver_lp (a d : ℝ) (i : RealMode) (hf : MemLp f 2 volume) :
    MemLp (driver a d i f) 2 spaceTimeMeasure := by
  have hg : Continuous (fun z => sigmaStar a d * (-(probe i).gradient z)) :=
    continuous_const.mul (probe i).gradient_cont.neg
  have hm : AEStronglyMeasurable (driver a d i f) spaceTimeMeasure :=
    (hf.aestronglyMeasurable.comp_fst (ν := vectorMeasure)).mul
      (hg.aestronglyMeasurable (μ := vectorMeasure)).comp_snd
  apply (memLp_two_iff_integrable_sq hm).mpr
  simp only [driver,mul_pow]
  exact hf.integrable_sq.mul_prod (show Integrable
    (fun z => (sigmaStar a d)^2 * (-(probe i).gradient z)^2) vectorMeasure from
    (continuous_const.mul ((probe i).gradient_cont.neg.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

def source (a d : ℝ) (i : RealMode) (hf : MemLp f 2 volume) : SpaceTime :=
  (driver_lp a d i hf).toLp _

theorem source_inner (ha : 0 < a) (hd : 0 < d) (i j : RealMode)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℝ (source a d i hf) (source a d j hg) =
      (∫ u, f u * g u) * (if i = j then 1/(a*d^2)*rate i else 0) := by
  rw [← RealMode.energy,Probe.energy,← (probe i).gradient_inner,← integral_const_mul,
    ← integral_prod_mul (μ := volume) (ν := vectorMeasure),random_inner]
  apply integral_congr_ae
  filter_upwards [(driver_lp a d i hf).coeFn_toLp,(driver_lp a d j hg).coeFn_toLp] with z hx hy
  unfold source
  rw [hx,hy,driver,driver,← sigmaStar_sq ha hd]
  ring

end Kawasaki.Convolution

