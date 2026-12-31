import Kawasaki.EnergyCylinderTest
import Kawasaki.EnergyTestClosure

/-! Density of smooth finite-coordinate tests with the same supremum bound. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}
variable {k : Frequency} {j m : ℕ} {U : Spectrum}
open Wick
variable {γ : ℝ} {u : ℝ} {R : ProductRule (1/2) roughOrder C}
variable {r₀ : ℝ} {S : Set ℝ}
variable {z : Phase} {v : Noise T} {l : Window T}
variable {b : ℝ → Phase}
variable {Q : Measure (Noise T)} {σ : ℝ}
variable {W : Fin 3 → Paths H T} {h : Window T} {J : Noise T → Trajectory T}

variable {β : Noise T → ℝ → Phase} {ξ : Noise T → ℝ} {hr : 0 < r₀}
variable {f : Phase → ℝ} {c : ℝ}
open scoped ContDiff BoundedContinuousFunction
variable {ε : ℝ} {φ : Modes n → ℝ}

theorem smooth_cylinders (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    ∃ g : ∀ n, Modes n → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      (∀ n x, |g n x| ≤ 1) ∧ ∀ x, Tendsto (fun n => g n (analyze n x)) atTop (𝓝 (f x)) := by
  choose g hd hk hu he using fun n : ℕ => approx_cylinder hf hb n (show 0 < (n:ℝ)+1 by positivity)
    (show 0 < 1/((n:ℝ)+1) by positivity)
  refine ⟨g,hd,hk,hu,fun x => ?_⟩
  have ht : Tendsto (fun n : ℕ => g n (analyze n x) - f (diskPhase n x)) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun n : ℕ => 2 * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    apply squeeze_zero_norm' _ h₀
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with n hn
    exact he n x (hn.trans (lt_add_one _).le)
  simpa only [sub_add_cancel,zero_add,Function.comp_apply] using
    ht.add ((hf.tendsto x).comp (diskPhase_limit x))

theorem smooth_closure {μ η : Measure Phase} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (h : ∀ g : Phase → ℝ, SmoothTest g 1 → |(∫ z, g z ∂μ) - ∫ z, g z ∂η| ≤ K)
    (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1) :
    |(∫ z, f z ∂μ) - ∫ z, f z ∂η| ≤ K := by
  refine test_closure (fun g hg => ?_) hf hb
  obtain ⟨u,hd,hk,hu,he⟩ := smooth_cylinders g.continuous hg
  have ht (μ : Measure Phase) [IsFiniteMeasure μ] :
      Tendsto (fun n => ∫ x, u n (analyze n x) ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((hd n).continuous.comp (analyze_cont n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun _ => hu n _) (ae_of_all _ he)
  exact le_of_tendsto' ((ht μ).sub (ht η)).abs fun n => h _ (cylinder_test (hd n) (hk n) (hu n))

end Kawasaki.Energy

