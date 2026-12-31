import Kawasaki.EnergyErgodic

/-! Superlevel sets of a stationary density are invariant. -/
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
variable {κ : Kernel Phase Phase} [IsMarkovKernel κ] {μ η ξ : Measure Phase}
    {S : Set Phase} {r : ℝ}

def hit (κ : Kernel Phase Phase) (S : Set Phase) (x : Phase) := (κ x).real S

def SetFeller (κ : Kernel Phase Phase) := ∀ S, MeasurableSet S → Continuous (hit κ S)

omit [IsMarkovKernel κ] in
theorem hit_meas (hS : MeasurableSet S) : Measurable (hit κ S) :=
  (κ.measurable_coe hS).ennreal_toReal

theorem hit_unit (κ : Kernel Phase Phase) [IsMarkovKernel κ] (S : Set Phase) (x : Phase) :
    hit κ S x ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,(measureReal_mono (subset_univ S)).trans_eq probReal_univ⟩

def gap (κ : Kernel Phase Phase) (S : Set Phase) (x : Phase) :=
  S.indicator (1 : Phase → ℝ) x - hit κ S x

omit [IsMarkovKernel κ] in
theorem gap_meas (hS : MeasurableSet S) : Measurable (gap κ S) :=
  (measurable_one.indicator hS).sub (hit_meas hS)

theorem gap_bound (κ : Kernel Phase Phase) [IsMarkovKernel κ] (S : Set Phase) (x : Phase) :
    ‖gap κ S x‖ ≤ 1 := by
  have hh := hit_unit κ S x
  rw [gap,norm_eq_abs,abs_le]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx,Pi.one_apply]; constructor <;> linarith [hh.1,hh.2]
  rw [indicator_of_notMem hx]; constructor <;> linarith [hh.1,hh.2]

theorem gap_int [IsFiniteMeasure μ] (hS : MeasurableSet S) : Integrable (gap κ S) μ :=
  Integrable.of_bound (gap_meas hS).aestronglyMeasurable 1 (ae_of_all _ (gap_bound _ _))

theorem gap_mean [IsFiniteMeasure μ] (hm : κ ∘ₘ μ = μ) (hS : MeasurableSet S) :
    (∫ x, gap κ S x ∂μ) = 0 := by
  have hb : Integrable (hit κ S) μ := Integrable.of_bound (hit_meas hS).aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [norm_eq_abs,abs_of_nonneg (hit_unit _ _ _).1]
      exact (hit_unit κ S x).2)
  unfold gap
  rw [integral_sub ((show Integrable (1 : Phase → ℝ) μ from integrable_const _).indicator hS) hb]
  have he := kernel_test (κ := κ) (μ := μ)
    ((show Integrable (1 : Phase → ℝ) (κ ∘ₘ μ) from integrable_const _).indicator hS)
  rw [hm] at he
  simp_rw [integral_indicator_one hS] at he ⊢
  exact sub_eq_zero.mpr he

def density (η ξ : Measure Phase) (x : Phase) := (η.rnDeriv ξ x).toReal
def above (η ξ : Measure Phase) (r : ℝ) := {x | r < density η ξ x}

theorem above_meas (η ξ : Measure Phase) (r : ℝ) : MeasurableSet (above η ξ r) :=
  measurableSet_lt measurable_const (η.measurable_rnDeriv ξ).ennreal_toReal

theorem weighted_gap [IsFiniteMeasure η] [IsFiniteMeasure ξ]
    (hη : κ ∘ₘ η = η) (hξ : κ ∘ₘ ξ = ξ) (ha : η ≪ ξ) (hS : MeasurableSet S) (r : ℝ) :
    (∫ x, (density η ξ x - r) * gap κ S x ∂ξ) = 0 := by
  have hi : Integrable (density η ξ) ξ := Measure.integrable_toReal_rnDeriv
  simp_rw [sub_mul]
  rw [integral_sub (hi.mul_bdd (gap_meas hS).aestronglyMeasurable (ae_of_all _ (gap_bound κ S)))
    ((gap_int hS).const_mul _),integral_const_mul,gap_mean hξ hS,
    show (∫ x, density η ξ x * gap κ S x ∂ξ) = ∫ x, gap κ S x ∂η from integral_rnDeriv_smul ha,
    gap_mean hη hS,mul_zero,sub_zero]

end Kawasaki.Energy

