import Kawasaki.EnergyRemoveLocalizer

/-! Condition on the independent initial phase and then remove the cutoff at exactly twice the tail probability. -/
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

theorem bel_product [IsProbabilityMeasure Q] (H : Cutoff ρ) (hd : Dual ρ C)
    (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ) (D M A : ℝ) (hr : 0 < r₀)
    (hp : ‖p‖ ≤ L) (hq : ‖q‖ ≤ L) (hQ : Wiener 1 σ Q) (hσ : 0 < σ)
    (g : SmoothTest f 1) (hu : MeasurePreserving u₀ μ Q)
    (hm : Measurable U₀)
    (he : ∀ᵐ z ∂μ.prod η, U₀ z = ‖enhancedHeat zero_le_one H D ν n (z₀ z.2) (u₀ z.1)‖) :
    |∫ z, (f (diskRun zero_le_one ρ D M ν A χ n p (u₀ z.1) unitEnd) -
      f (diskRun zero_le_one ρ D M ν A χ n q (u₀ z.1) unitEnd)) ∂μ.prod η| ≤
      belCost H hr C ν A χ M 1 L σ * ‖p-q‖ + 2 * (μ.prod η).real {z | r₀ < U₀ z} := by
  have hi (p : Phase) := (g.meas zero_le_one H hn hν hc D M A unitEnd p).comp
    (hu.measurable.comp (measurable_fst : Measurable (@Prod.fst Ω Ψ)))
  refine remove_localizer hr ((hi p).sub (hi q)) hm (fun z =>
    (abs_sub _ _).trans ((add_le_add (g.bound _) (g.bound _)).trans (by norm_num))) ?_
  have hs := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
  filter_upwards [hs] with y hy
  let Y := localizedTest zero_le_one H D M ν A χ r₀ n (z₀ y) unitEnd f
  have eq : (∫ x, localizer r₀ (U₀ (x,y)) *
      (f (diskRun zero_le_one ρ D M ν A χ n p (u₀ x) unitEnd) -
      f (diskRun zero_le_one ρ D M ν A χ n q (u₀ x) unitEnd)) ∂μ) =
      (∫ w, Y p w ∂Q) - ∫ w, Y q w ∂Q := by
    have e (p : Phase) : (∫ w, Y p w ∂Q) = ∫ x, Y p (u₀ x) ∂μ := by
      rw [← hu.map_eq,integral_map hu.measurable.aemeasurable
        (g.localized_meas zero_le_one H hn hν hc D M A r₀ (z₀ y) unitEnd p).aestronglyMeasurable]
    have j (p : Phase) : Integrable (fun x => Y p (u₀ x)) μ :=
      Integrable.of_bound
        ((g.localized_meas zero_le_one H hn hν hc D M A r₀ (z₀ y) unitEnd p).comp
          hu.measurable).aestronglyMeasurable 1
        (ae_of_all _ fun _ => g.localized_bound zero_le_one H D M ν A χ r₀ n (z₀ y) unitEnd p _)
    rw [e p,e q,← integral_sub (j p) (j q)]
    apply integral_congr_ae
    filter_upwards [hy] with x hx
    change U₀ (x,y) = _ at hx
    rw [hx,mul_sub]
    rfl
  change |(∫ x, localizer r₀ (U₀ (x,y)) *
      (f (diskRun zero_le_one ρ D M ν A χ n p (u₀ x) unitEnd) -
      f (diskRun zero_le_one ρ D M ν A χ n q (u₀ x) unitEnd)) ∂μ)| ≤ _
  rw [eq]
  simpa only [mul_one,Y] using bel_segment H hd hn hν hc D M A hr (z₀ y) hp hq hQ hσ g

end Kawasaki.Energy

