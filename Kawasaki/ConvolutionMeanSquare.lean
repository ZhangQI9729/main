import Kawasaki.ConvolutionIto

/-! Finite-time Itô integrals are characterized in L² using only the given Brownian increments. -/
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
variable {F : ℝ → Sample → RealMode → ℝ}
variable {X : Ω → ℝ → RealMode → ℝ}

def LeftLimit (P : Measure Ω) (B : RealMode → ℝ → Ω → ℝ) (a d ν : ℝ)
    (X : Ω → ℝ → RealMode → ℝ) :=
  ∀ (i : RealMode) (u t : ℝ), u ≤ t →
    (∀ n, MemLp (fun w => left B a d ν i u t n w-interval X ν i u t w) 2 P) ∧
    Tendsto (fun n => ∫ w, (left B a d ν i u t n w-interval X ν i u t w)^2 ∂P) atTop (𝓝 0)

omit [IsProbabilityMeasure P] in
theorem Representation.ito (h : Representation ξ a d hν B F) (hb : TwoSided P B)
    (hξ : Driven ξ a d B) (ha : 0 < a) (hd : 0 < d) (h' : TwoSided Q B') :
    LeftLimit Q B' a d ν (field F B') := by
  intro i u t hut
  let X n := difference F a d ν i u t n
  have hm (n) : Measurable (X n) := h.diff_meas i u t n
  constructor
  · intro n
    change MemLp (X n ∘ record B') 2 Q
    rw [← memLp_map_measure_iff (hm n).aestronglyMeasurable h'.record_meas.aemeasurable,
      h'.law hb,memLp_map_measure_iff (hm n).aestronglyMeasurable hb.record_meas.aemeasurable]
    exact (Lp.memLp _).ae_eq (h.error hξ i hut n)
  have ht : Tendsto (fun n => ‖remainder a d hν i u t n‖^2) atTop (𝓝 0) := by
    simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0)] using
      ((remainder_limit ha hd hν i hut).norm.pow 2)
  apply ht.congr
  intro n
  change _ = ∫ w, X n (record B' w)^2 ∂Q
  rw [hb.transfer h' (fun z => X n z ^ 2) ((hm n).pow_const _),
    ← LinearIsometry.norm_map ξ.action,← random_second]
  apply integral_congr_ae
  filter_upwards [h.error hξ i hut n] with w hw
  rw [hw]
  rfl

end Kawasaki.Convolution

