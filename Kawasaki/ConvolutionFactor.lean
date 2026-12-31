import Kawasaki.ConvolutionMesh

/-! Factor the convolution through the Brownian observations themselves by L² closure. -/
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
abbrev Sample := Label → ℝ
variable {F : ℝ → Sample → RealMode → ℝ}

def Observable (B : RealMode → ℝ → Ω → ℝ) (P : Measure Ω) (X : Lp ℝ 2 P) :=
  ∃ f : Sample → ℝ, Measurable f ∧ X =ᵐ[P] f ∘ record B

omit [IsProbabilityMeasure P] in
theorem Observable.closed {X : Lp ℝ 2 P} {Y : ℕ → Lp ℝ 2 P}
    (h : ∀ n, Observable B P (Y n)) (he : Tendsto Y atTop (𝓝 X)) :
    Observable B P X := by
  choose f hm hf using h
  obtain ⟨u,_,hu⟩ := (tendstoInMeasure_of_tendsto_Lp he).exists_seq_tendsto_ae
  refine ⟨fun x => limUnder atTop fun n => f (u n) x,
    (StronglyMeasurable.limUnder (l := atTop) (f := fun n => f (u n))
      (fun _ => (hm _).stronglyMeasurable)).measurable,?_⟩
  filter_upwards [hu,ae_all_iff.mpr hf] with w hw hw'
  exact (hw.congr (fun j => hw' (u j))).limUnder_eq.symm

omit [IsProbabilityMeasure P] in
theorem Driven.recent_observable (h : Driven ξ a d B) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) (i : RealMode) (hut : u ≤ t) :
    Observable B P (ξ.action (recent a d hν u t i)) := by
  let c := OU.amplitude a d i
  let f := OU.kernel (OU.damping ν 0 i) t
  have hh := (ξ.action.continuous.tendsto _).comp
    ((step_limit ha hd i hut (OU.kernel_cont (OU.damping ν 0 i) t)).const_smul c)
  rw [recent_kernel ha hd hν i hut]
  apply Observable.closed _ hh
  intro n
  refine ⟨fun x => c * meshSum x i u t f n,measurable_const.mul (meshSum_meas _ _ _ _ _),?_⟩
  filter_upwards [Lp.coeFn_smul c (ξ.action (step a d i u t f n)),h.mesh i hut f n] with w hx hy
  change ξ.action (c • step a d i u t f n) w = _
  rw [map_smul,hx,Pi.smul_apply,smul_eq_mul,hy]
  rfl

end Kawasaki.Convolution

