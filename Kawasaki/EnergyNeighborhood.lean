import Kawasaki.EnergyTestClosure

/-! Uniform local continuity in total variation for every positive time. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {σ : ℝ} {Q : Measure (Noise T)} {B : RealMode → ℝ → W → ℝ}
  {x y z : Phase} {w u : Noise T} {L : ℝ}
open scoped BoundedContinuousFunction
variable {δ R ε : ℝ}
namespace Evolution
variable (E : Evolution H M D ν A χ σ T)

theorem modulus_zero : Tendsto (fun n : ℕ => E.modulus n (mesh n)) atTop (𝓝 0) := by
  have hp := ((((Real.continuous_exp.tendsto _).comp
    (((mesh_limit.pow 2).const_mul T).div_const σ)).sub_const 1).sqrt).add
    (E.safe_limit.const_mul 2)
  simpa only [modulus,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,exp_zero,sub_self,
    sqrt_zero,add_zero] using hp

theorem tv_local (hT : 0 < T) (hσ : 0 < σ) (x : Phase) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ f : Phase → ℝ, Measurable f → (∀ z, ‖f z‖ ≤ 1) →
      |(∫ z, f z ∂E.transition y) - ∫ z, f z ∂E.transition x| < ε := by
  obtain ⟨n,hn⟩ := (E.modulus_zero.eventually_lt_const hε).exists
  let L := ‖x‖^2 + 1 + T*(mesh n)^2
  have hx : ‖x‖^2 < L := by unfold L; linarith [mul_nonneg hT.le (sq_nonneg (mesh n))]
  have ha : T*(mesh n)^2 ≤ L := le_add_of_nonneg_left (by positivity)
  have hy := ((continuous_id.tendsto x).norm.pow 2).eventually_lt_const hx
  have hd : Continuous (fun y : Phase => exp (pairCost E.G.C ν χ n L)*(‖y-x‖/T)^2) :=
    continuous_const.mul ((((continuous_id.sub continuous_const).norm).div_const T).pow 2)
  have hm : exp (pairCost E.G.C ν χ n L)*(‖x-x‖/T)^2 < (mesh n)^2 := by
    simp only [sub_self,norm_zero,zero_div,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact pow_pos (mesh_pos _) _
  filter_upwards [hy,(hd.tendsto x).eventually_lt_const hm] with y hyl hym f hf hb
  exact lt_of_le_of_lt (test_closure (E.modulus_all hT hσ (mesh_pos n) hyl hx ha hym) hf hb) hn

end Evolution

end Kawasaki.Energy

