import Kawasaki.ConvolutionTripleTail
import Kawasaki.EnergyBELConvergence

/-! Pass the unlocalized estimates to time one with the exact supremum of the Wick triple tail. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Convolution
open Energy ProbabilityTheory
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
variable {Q : Measure (Noise 1)} {σ : ℝ}
variable {W : Fin 3 → Paths H T} {h : Window T} {J : Noise T → Trajectory T}

variable {β : Noise T → ℝ → Phase} {ξ : Noise T → ℝ} {hr : 0 < r₀}
variable {f : Phase → ℝ} {c : ℝ}
variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {μ : Measure Ω} {η : Measure Ψ} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    {u₀ : Ω → Noise 1} {z₀ : Ψ → Phase} {U₀ : Ω × Ψ → ℝ}
variable {φ : ℕ → ℕ} {E : Evolution H M D ν A χ σ 1}
    {Y₀ : Ω × Ψ → Fin 3 → Paths H 1}

theorem bel_pass (E : Evolution H M D ν A χ σ 1) (hd : Dual ρ C)
    (hc : 0 < χ) (hσ : 0 < σ) (hr : 0 < r₀)
    (g : SmoothTest f 1) (hp : ‖p‖ ≤ L) (hq : ‖q‖ ≤ L)
    (hu : MeasurePreserving u₀ μ E.Q) (hφ : StrictMono φ)
    {Z₀ : Ω × Ψ → C(Window 1,Spectrum)} (hy : Limits (μ.prod η) H (1/8) 0 D Z₀ Y₀)
    (he : ∀ᵐ z ∂μ.prod η, GalerkinOn zero_le_one H M D ν A χ (u₀ z.1) (Y₀ z)
      (fun p => E.run p (u₀ z.1)) φ)
    (hz : ∀ᵐ z ∂μ.prod η, ∀ n : ℕ, 0 < n →
      enhancedHeat zero_le_one H D ν n (z₀ z.2) (u₀ z.1) = triple Z₀ H (1/8) D true n z) :
    |(∫ x, f x ∂E.transition p) - ∫ x, f x ∂E.transition q| ≤
      belCost H hr C ν A χ M 1 L σ * ‖p-q‖ + 2 * tripleTail (μ.prod η) H D Z₀ r₀ := by
  have ht := E.galerkin_test hc g hu hφ he
  apply le_of_tendsto ((ht p).sub (ht q)).abs
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with j hj
  have hm (p : Phase) : Integrable
      (fun z => f (diskRun zero_le_one ρ D M ν A χ (φ j) p (u₀ z.1) unitEnd)) (μ.prod η) :=
    Integrable.of_bound ((g.meas zero_le_one H hj E.G.hn hc D M A unitEnd p).comp
      (hu.measurable.comp measurable_fst)).aestronglyMeasurable 1 (ae_of_all _ fun _ => g.bound _)
  have hx : Measurable (triple Z₀ H (1/8) D true (φ j)) :=
    measurable_pi_lambda _ fun i => (Wick.pathCutoffs_meas hy.measurable H (1/8)
      D (i.val+1) true _).measurable
  rw [← integral_sub (hm p) (hm q)]
  exact (bel_product H hd hj E.G.hn hc D M A hr hp hq E.wiener hσ g hu hx.norm
    (z₀ := z₀) (hz.mono fun z h => congrArg norm (h _ hj).symm)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_tripleTail _ _ _ _ _ _) (by norm_num)))

end Kawasaki.Convolution

