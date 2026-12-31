import Kawasaki.ConvolutionStep

/-! Mean-square convergence of the left-endpoint sums for a deterministic continuous temporal integrand. -/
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

theorem step_limit (ha : 0 < a) (hd : 0 < d) (i : RealMode)
    (hut : u ≤ t) (hf : Continuous f) :
    Tendsto (step a d i u t f) atTop (𝓝 (weighted a d i hf u t)) := by
  have h₁ : Tendsto (fun n => ‖step a d i u t f n‖^2) atTop (𝓝 (∫ x in u..t, f x ^ 2)) := by
    simp_rw [step_square ha hd i hut]
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_one] using
      OU.weighted_limit hut (hf.pow 2) (continuous_const (y := (1:ℝ))) (fun x _ => x)
        (fun _ _ h => ⟨le_rfl,h⟩)
  have h₂ : Tendsto (fun n => inner ℝ (step a d i u t f n) (weighted a d i hf u t))
      atTop (𝓝 (∫ x in u..t, f x ^ 2)) := by
    simp_rw [step_inner ha hd i hut,sq]
    exact OU.weighted_limit hut hf hf (fun x _ => x) (fun _ _ h => ⟨le_rfl,h⟩)
  have hh := (h₁.sub (h₂.const_mul 2)).add_const (‖weighted a d i hf u t‖^2)
  rw [weighted_norm ha hd i hf hut] at hh
  simp only [show ∀ x : ℝ, x-2*x+x = 0 from fun x => by ring] at hh
  rw [tendsto_iff_dist_tendsto_zero]
  have he : Tendsto (fun n => dist (step a d i u t f n) (weighted a d i hf u t) ^ 2)
      atTop (𝓝 0) := by
    simp only [dist_eq_norm,norm_sub_sq_real,weighted_norm ha hd i hf hut]
    exact hh
  simpa only [sqrt_sq dist_nonneg,sqrt_zero] using he.sqrt

def meshSum (x : Label → ℝ) (i : RealMode) (u t : ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  timeSum u t n (fun s v => f s * (x (i,v)-x (i,s)))

theorem meshSum_meas (i : RealMode) (u t : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    Measurable (fun x => meshSum x i u t f n) := by
  unfold meshSum timeSum
  fun_prop

omit [IsProbabilityMeasure P] in
theorem Driven.mesh (h : Driven ξ a d B) (i : RealMode)
    (hut : u ≤ t) (f : ℝ → ℝ) (n : ℕ) :
    ξ.action (step a d i u t f n) =ᵐ[P] fun w => meshSum (record B w) i u t f n := by
  rw [step,map_sum]
  simp only [map_smul]
  exact lp_sum_rep (fun l => ξ.action (cell a d i u t n l))
    (fun l w => B i (node u t n (l+1)) w-B i (node u t n l) w)
    (fun _ => (h.inc i (node_mono hut n (Nat.le_succ _))).symm) (range (n+1))
    (fun l => f (node u t n l))

end Kawasaki.Convolution

