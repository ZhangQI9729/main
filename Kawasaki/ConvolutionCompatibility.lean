import Kawasaki.ConvolutionEnergy
import Kawasaki.EnergyEnhancedDifference

/-! All three path powers have the same Fourier data in the different negative regularity spaces. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode JumpSystem
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν} {B : RealMode → ℝ → Ω → ℝ}
  {ρ : Plane → ℝ} {H : Cutoff ρ} {X : Ω → ℝ → RealMode → ℝ}
  {Z : Ω → C(Window T,Spectrum)}
open TopologicalSpace
open Energy Comparison
variable {Y : Ω → Fin 3 → C(Window T,Little H roughOrder)}
  {χ A σ : ℝ} {Q : Measure (Noise T)}
variable {φ ψ : ℕ → ℕ}

variable {V : Ω → Fin 3 → C(Window T,Little H (-s))}
  {U : Ω → Fin 3 → C(Window T,Little H (-r))}

omit [IsProbabilityMeasure P] in
theorem Limits.compatible (hy : Limits P H s M D Z V) (hu : Limits P H r M D Z U) :
    ∀ᵐ w ∂P, ∀ j t, coeff H (-s) (V w j t) = coeff H (-r) (U w j t) := by
  have hv := Wick.probability_of_moments (hy.approximants false) hy.lp (hy.convergence false)
  have hw := Wick.probability_of_moments (hu.approximants false) hu.lp (hu.convergence false)
  obtain ⟨φ,hφ,hv'⟩ := hv.exists_seq_tendsto_ae
  obtain ⟨ψ,hψ,hw'⟩ := (hw.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hv',hw'] with w hh hk j t
  funext k
  have he := ((coeff_cont H (-s) k).tendsto _).comp (((continuous_eval_const t).tendsto _).comp
    (((continuous_apply j).tendsto _).comp (hh.comp hψ.tendsto_atTop)))
  have hf := ((coeff_cont H (-r) k).tendsto _).comp (((continuous_eval_const t).tendsto _).comp
    (((continuous_apply j).tendsto _).comp hk))
  refine tendsto_nhds_unique (he.congr ?_) hf
  intro n
  change coeff H (-s) (Chaos.power H (-s) D (j.val+1) false (φ (ψ n)) (Z w t)) k =
    coeff H (-r) (Chaos.power H (-r) D (j.val+1) false (φ (ψ n)) (Z w t)) k
  rw [Chaos.power_coeff,Chaos.power_coeff]

omit [IsProbabilityMeasure P] in
theorem Limits.norm_le (hy : Limits P H s M D Z V) (hu : Limits P H r M D Z U) (hs : r ≤ s) :
    ∀ᵐ w ∂P, ∀ j t, ‖V w j t‖ ≤ ‖U w j t‖ := by
  filter_upwards [hy.compatible hu] with w hh j t
  apply little_of_bound H
  rw [hh]
  exact (little_bound H _ _).weaker (neg_le_neg hs)

end Kawasaki.Convolution

