import Kawasaki.ConvolutionFactor

/-! The full infinite-past integral is a Borel function of the input Brownian coordinates at every deterministic time. -/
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

theorem recent_limit (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (t : ℝ) (i : RealMode) :
    Tendsto (fun n : ℕ => recent a d hν (t-n) t i) atTop (𝓝 (kernel a d hν t i)) := by
  have hc : Tendsto (fun n : ℕ => exp (-(OU.damping ν 0 i*n))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
      (tendsto_natCast_atTop_atTop.const_mul_atTop (positive hν i)))
  have hn (u : ℝ) : ‖kernel a d hν u i‖ = ‖kernel a d hν t i‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((kernel_norm ha hd hν _ _).trans (kernel_norm ha hd hν _ _).symm)
  rw [tendsto_iff_dist_tendsto_zero]
  apply (show Tendsto (fun n : ℕ => exp (-(OU.damping ν 0 i*n))*‖kernel a d hν t i‖)
    atTop (𝓝 0) from by simpa using hc.mul_const ‖kernel a d hν t i‖).congr
  intro n
  rw [dist_eq_norm,recent,sub_sub_cancel,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    hn (t-n),Real.norm_of_nonneg (exp_pos _).le]

structure Representation (ξ : Isonormal P SpaceTime) (a d : ℝ) (hν : 0 < ν)
    (B : RealMode → ℝ → Ω → ℝ) (F : ℝ → Sample → RealMode → ℝ) : Prop where
  measurable : ∀ t, Measurable (F t)
  represents : ∀ t, ∀ᵐ w ∂P, F t (record B w) = process ξ a d hν t w

omit [IsProbabilityMeasure P] in
theorem Driven.representation (h : Driven ξ a d B) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) : ∃ F, Representation ξ a d hν B F := by
  have hh (t : ℝ) (i : RealMode) : Observable B P (ξ.action (kernel a d hν t i)) := by
    apply Observable.closed _ ((ξ.action.continuous.tendsto _).comp (recent_limit ha hd hν t i))
    exact fun _ => h.recent_observable ha hd hν i (sub_le_self _ (by positivity))
  choose G hm he using hh
  refine ⟨fun t z i => G t i z,fun _ => measurable_pi_lambda _ (hm _),fun t => ?_⟩
  filter_upwards [ae_all_iff.mpr (he t)] with w hw
  exact funext fun i => (hw i).symm

end Kawasaki.Convolution

