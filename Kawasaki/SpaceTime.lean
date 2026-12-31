import Kawasaki.FourierBrownian
import Kawasaki.NormalWave

/-! Real vector fields as functions of time, component and position,
with Lebesgue, counting and Haar measure respectively. -/
open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace Kawasaki

def vectorMeasure := (Measure.count : Measure (Fin 2)).prod haarTorus
instance : IsFiniteMeasure vectorMeasure := by unfold vectorMeasure; infer_instance

def spaceTimeMeasure := (volume : Measure ℝ).prod vectorMeasure
abbrev SpaceTime := Lp ℝ 2 spaceTimeMeasure

def Probe.gradient (p : Probe) (z : Fin 2 × Torus) := testGradient p.support p.z z.1 z.2

theorem Probe.gradient_cont (p : Probe) : Continuous p.gradient := by
  rw [continuous_prod_of_discrete_left]
  intro i
  exact continuous_finset_sum _ fun k _ => torusWave_cont k (gradSymbol k i * p.z k)

theorem Probe.gradient_inner (p q : Probe) :
    (∫ z, p.gradient z * q.gradient z ∂vectorMeasure) =
    gradientPair p.support q.support p.z q.z := by
  have hi : Integrable (fun z => p.gradient z * q.gradient z) vectorMeasure :=
    (p.gradient_cont.mul q.gradient_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold vectorMeasure at *
  rw [integral_prod _ hi,integral_count]
  rfl

def timeIndicator (t : ℝ≥0) := (Icc (0:ℝ) t.val).indicator (fun _ => (1:ℝ))

theorem timeIndicator_lp (t : ℝ≥0) : MemLp (timeIndicator t) 2 volume :=
  memLp_indicator_const _ measurableSet_Icc _ (Or.inr measure_Icc_lt_top.ne)

theorem timeIndicator_inner (s t : ℝ≥0) :
    ∫ r, timeIndicator s r * timeIndicator t r = min s.val t.val := by
  have he (r : ℝ) : timeIndicator s r * timeIndicator t r =
      ((Icc 0 s.val) ∩ Icc 0 t.val).indicator (fun _ => (1:ℝ)) r := by
    by_cases hs : r ∈ Icc 0 s.val <;> by_cases ht : r ∈ Icc 0 t.val <;>
      simp only [timeIndicator,Set.indicator,mem_inter_iff,hs,ht] <;> simp
  simp_rw [he,Icc_inter_Icc]
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
    sup_idem,sub_zero,max_eq_left (le_min s.property t.property),smul_eq_mul,mul_one]

def Probe.negGrad (p : Probe) (t : ℝ≥0) (z : ℝ × Fin 2 × Torus) :=
  timeIndicator t z.1 * (-p.gradient z.2)

theorem Probe.negGrad_lp (p : Probe) (t : ℝ≥0) :
    MemLp (p.negGrad t) 2 spaceTimeMeasure := by
  have hm : Measurable (p.negGrad t) :=
    ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
      (p.gradient_cont.measurable.comp measurable_snd).neg
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  simp only [negGrad,mul_pow,neg_sq]
  have hi : Integrable (fun z => p.gradient z ^ 2) vectorMeasure :=
    (p.gradient_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (timeIndicator_lp t).integrable_sq.mul_prod hi

def Probe.direction (p : Probe) (t : ℝ≥0) : SpaceTime := (p.negGrad_lp t).toLp _

theorem Probe.direction_inner (p q : Probe) (s t : ℝ≥0) :
    inner ℝ (p.direction s) (q.direction t) =
      min s.val t.val * gradientPair p.support q.support p.z q.z := by
  rw [random_inner,← timeIndicator_inner,← p.gradient_inner,
    ← integral_prod_mul (μ := volume) (ν := vectorMeasure)]
  apply integral_congr_ae
  filter_upwards [(p.negGrad_lp s).coeFn_toLp,(q.negGrad_lp t).coeFn_toLp] with z h1 h2
  unfold direction
  rw [h1,h2,negGrad,negGrad]
  ring

end Kawasaki
