import Kawasaki.EnergyBELProduct
import Kawasaki.EnergyGalerkinOn

/-! Convergence of finite-dimensional expectations to the given time-one Markov kernel. -/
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
variable {Q : Measure (Noise 1)} {σ : ℝ}
variable {W : Fin 3 → Paths H T} {h : Window T} {J : Noise T → Trajectory T}

variable {β : Noise T → ℝ → Phase} {ξ : Noise T → ℝ} {hr : 0 < r₀}
variable {f : Phase → ℝ} {c : ℝ}
variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {μ : Measure Ω} {η : Measure Ψ} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    {u₀ : Ω → Noise 1} {z₀ : Ψ → Phase} {U₀ : Ω × Ψ → ℝ}
variable {φ : ℕ → ℕ} {E : Evolution H M D ν A χ σ 1}
    {Y₀ : Ω × Ψ → Fin 3 → Paths H 1}

theorem Evolution.galerkin_test (E : Evolution H M D ν A χ σ 1) (hc : 0 < χ)
    (g : SmoothTest f 1) (hu : MeasurePreserving u₀ μ E.Q)
    (hφ : StrictMono φ)
    (he : ∀ᵐ z ∂μ.prod η, GalerkinOn zero_le_one H M D ν A χ (u₀ z.1) (Y₀ z)
      (fun p => E.run p (u₀ z.1)) φ) (p : Phase) :
    Tendsto (fun j => ∫ z, f (diskRun zero_le_one ρ D M ν A χ (φ j) p (u₀ z.1) unitEnd)
      ∂μ.prod η) atTop (𝓝 (∫ x, f x ∂E.transition p)) := by
  have hh : MeasurePreserving (fun z : Ω × Ψ => u₀ z.1) (μ.prod η) E.Q :=
    hu.comp measurePreserving_fst
  have ht : (∫ x, f x ∂E.transition p) = ∫ z, f (E.finish p (u₀ z.1)) ∂μ.prod η := by
    rw [E.test g.diff.continuous.measurable,← hh.map_eq]
    exact integral_map hh.measurable.aemeasurable
      (g.diff.continuous.measurable.comp (E.finish_meas p)).aestronglyMeasurable
  rw [ht]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1) _ _ (integrable_const _)
  · filter_upwards [he] with z hz
    exact ((g.diff.continuous.comp (continuous_eval_const unitEnd)).tendsto _).comp (hz.limit p)
  · filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with j hj
    exact ((g.meas zero_le_one H hj E.G.hn hc D M A unitEnd p).comp
      hh.measurable).aestronglyMeasurable
  exact Eventually.of_forall fun _ => ae_of_all _ fun _ => g.bound _

end Kawasaki.Energy

