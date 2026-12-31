import Kawasaki.ConvolutionFullExtension
import Kawasaki.ConvolutionGalerkin

/-! A Borel version of the stationary field at time t using only the Brownian observations through t. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode JumpSystem
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν} {B : RealMode → ℝ → Ω → ℝ}
  {ρ : Plane → ℝ} {H : Cutoff ρ} {X : Ω → ℝ → RealMode → ℝ}
  {Z : Ω → C(Window T,Spectrum)}
open TopologicalSpace
open Energy Comparison
variable {Y : Ω → Fin 3 → C(Window T,Little H roughOrder)}
  {χ A σ : ℝ} {Q : Measure (Noise T)}
variable {φ ψ : ℕ → ℕ}
variable {F : ℝ → Sample → RealMode → ℝ} {u : ℝ}
open Finset hiding Ioc Icc Ioo Iic Ioi

def through (t : ℝ) (z : Sample) : Sample := fun j => z (j.1, min j.2 t)

theorem through_meas (t : ℝ) : Measurable (through t) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem past_sum (z : Sample) (i : RealMode) (hu : u ≤ t) (f : ℝ → ℝ) (n : ℕ) :
    meshSum (through t z) i u t f n = meshSum z i u t f n := by
  unfold meshSum timeSum
  apply sum_congr rfl
  intro l hl
  obtain ⟨_,h₁,h₂⟩ := node_bounds hu hl
  simp only [through,min_eq_left h₂,min_eq_left (h₁.trans h₂)]

def before (B : RealMode → ℝ → Ω → ℝ) (t : ℝ) := fun i s => B i (min s t)

omit [IsProbabilityMeasure P] in
theorem Driven.past_observable (h : Driven ξ a d B) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) (i : RealMode) (t : ℝ) :
    Observable (before B t) P (ξ.action (kernel a d hν t i)) := by
  apply Observable.closed _ ((ξ.action.continuous.tendsto _).comp (recent_limit ha hd hν t i))
  intro m
  let u := t-(m:ℝ)
  have hut : u ≤ t := sub_le_self _ (by positivity)
  let c := OU.amplitude a d i
  let f := OU.kernel (OU.damping ν 0 i) t
  have hh := (ξ.action.continuous.tendsto _).comp
    ((step_limit ha hd i hut (OU.kernel_cont (OU.damping ν 0 i) t)).const_smul c)
  change Observable _ _ (ξ.action (recent a d hν u t i))
  rw [recent_kernel ha hd hν i hut]
  apply Observable.closed _ hh
  intro n
  refine ⟨fun x => c * meshSum x i u t f n,measurable_const.mul (meshSum_meas _ _ _ _ _),?_⟩
  filter_upwards [Lp.coeFn_smul c (ξ.action (step a d i u t f n)),h.mesh i hut f n] with w hx hy
  change ξ.action (c • step a d i u t f n) w = c * meshSum (through t (record B w)) i u t f n
  rw [map_smul,hx,Pi.smul_apply,smul_eq_mul,hy,past_sum _ _ hut]

omit [IsProbabilityMeasure P] in
theorem Driven.causal (h : Driven ξ a d B) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) :
    ∃ F, Representation ξ a d hν B F ∧
      ∀ t z, F t z = F t (through t z) := by
  choose G hm he using fun t i => h.past_observable ha hd hν i t
  refine ⟨fun t z i => G t i (through t z),⟨fun t => measurable_pi_lambda _ fun i =>
    (hm t i).comp (through_meas t),fun t => ?_⟩,?_⟩
  · filter_upwards [ae_all_iff.mpr (he t)] with w hw
    exact funext fun i => (hw i).symm
  intro t z
  have h' : through t (through t z) = through t z := by
    funext j
    simp [through]
  simp only [h']

end Kawasaki.Convolution

