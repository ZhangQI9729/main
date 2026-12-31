import Kawasaki.EnergyHeatPowers

/-! Eliminating a random localization after conditioning on the independent past. -/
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

theorem remove_localizer (hr : 0 < r₀) {X U : Ω × Ψ → ℝ}
    (hx : Measurable X) (hu : Measurable U) (hb : ∀ z, |X z| ≤ 2)
    (hg : ∀ᵐ y ∂η, |∫ x, localizer r₀ (U (x,y)) * X (x,y) ∂μ| ≤ K) :
    |∫ z, X z ∂μ.prod η| ≤ K + 2 * (μ.prod η).real {z | r₀ < U z} := by
  let F (z) := localizer r₀ (U z) * X z
  have hi : Integrable X (μ.prod η) := Integrable.of_bound hx.aestronglyMeasurable 2 (ae_of_all _ hb)
  have hm : Measurable F := ((localizer_smooth r₀).continuous.measurable.comp hu).mul hx
  have hj : Integrable F (μ.prod η) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 2
    refine ae_of_all _ fun z => ?_
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (localizer_mem _ _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (localizer_mem _ _).2).trans (hb z)
  have hl : |∫ z, F z ∂μ.prod η| ≤ K := by
    rw [integral_prod_symm _ hj]
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := η) (f := fun y => ∫ x, F (x,y) ∂μ) (C := K) hg
  have hs : MeasurableSet {z | r₀ < U z} := measurableSet_lt measurable_const hu
  have hd : |(∫ z, X z ∂μ.prod η) - ∫ z, F z ∂μ.prod η| ≤ 2 * (μ.prod η).real {z | r₀ < U z} := by
    rw [← integral_sub hi hj,← Real.norm_eq_abs,mul_comm,← smul_eq_mul,← integral_indicator_const _ hs]
    refine norm_integral_le_of_norm_le ((integrable_const _).indicator hs) (ae_of_all _ fun z => ?_)
    unfold F
    rw [← one_sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg
      (sub_nonneg.mpr (localizer_mem _ _).2)]
    by_cases h : z ∈ {z | r₀ < U z}
    · rw [indicator_of_mem h]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (localizer_mem _ _).1)).trans (hb z)
    rw [indicator_of_notMem h,localizer_one hr (not_lt.mp (show ¬ r₀ < U z from h)),sub_self,zero_mul]
  rw [abs_le] at hl hd ⊢
  constructor <;> linarith

end Kawasaki.Energy

