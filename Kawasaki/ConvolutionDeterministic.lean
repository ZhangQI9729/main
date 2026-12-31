import Kawasaki.ConvolutionBrownianLaw

/-! Hilbert space integrands for continuous deterministic weights on a finite interval. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {f g : ℝ → ℝ} {u v : ℝ}
variable {B : RealMode → ℝ → Ω → ℝ} {ι : Type} [Fintype ι]
variable {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {B' : RealMode → ℝ → Ω' → ℝ} {n : ℕ}
open JumpSystem
open Finset hiding Ioc Icc Ioo Iic Ioi
variable {l m : ℕ}

theorem indicator_sq (u t : ℝ) (f : ℝ → ℝ) :
    (fun y => ((Ioc u t).indicator f y)^2) = (Ioc u t).indicator (fun y => f y ^ 2) := by
  funext y
  by_cases hy : y ∈ Ioc u t <;> simp [hy]

theorem interval_lp (hf : Continuous f) (u t : ℝ) :
    MemLp ((Ioc u t).indicator f) 2 volume := by
  apply (memLp_two_iff_integrable_sq (hf.measurable.indicator measurableSet_Ioc).aestronglyMeasurable).mpr
  rw [indicator_sq,integrable_indicator_iff measurableSet_Ioc]
  exact ((hf.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self

def weighted (a d : ℝ) (i : RealMode) (hf : Continuous f) (u t : ℝ) :=
  channel a d i (interval_lp hf u t)

theorem weighted_norm (ha : 0 < a) (hd : 0 < d) (i : RealMode) (hf : Continuous f) (hut : u ≤ t) :
    ‖weighted a d i hf u t‖^2 = ∫ y in u..t, f y ^ 2 := by
  rw [weighted,channel_norm ha hd,indicator_sq,integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le hut]

theorem edge_inner (ha : 0 < a) (hd : 0 < d) (i : RealMode) (hf : Continuous f)
    (hus : u ≤ s) (hsv : s ≤ v) (hvt : v ≤ t) :
    inner ℝ (edge a d i s v) (weighted a d i hf u t) = ∫ y in s..v, f y := by
  rw [edge,weighted,channel_inner ha hd,if_pos rfl,intervalIntegral.integral_of_le hsv,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc s v
  · have hx' := Ioc_subset_Ioc hus hvt hx
    simp [segment,hx,hx']
  simp [segment,hx]

theorem recent_kernel (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (i : RealMode) (hut : u ≤ t) :
    recent a d hν u t i = OU.amplitude a d i •
      weighted a d i (OU.kernel_cont (OU.damping ν 0 i) t) u t := by
  rw [weighted,channel,smul_inv_smul₀ (OU.amplitude_pos ha hd i).ne']
  apply Lp.ext
  refine EventuallyEq.trans ?_ (driver_lp a d i
    (interval_lp (OU.kernel_cont (OU.damping ν 0 i) t) u t)).coeFn_toLp.symm
  exact recent_eq a d hν hut i

end Kawasaki.Convolution

