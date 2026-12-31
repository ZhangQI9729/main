import Kawasaki.TraceFull

/-! The countable observed input consists of the initial spectrum
and unnormalised real noise coordinates on a dense set of times. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
variable {W W' : Type} [m : MeasurableSpace W] [m' : MeasurableSpace W']
    {P : Measure W} {P' : Measure W'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Y : FieldVersions H W} {Y' : FieldVersions H W'} {U V U' V' : WickMap H}
    {T M d : ℝ} {φ : ℕ → ℕ} {r : ℕ}

variable (ht : 0 ≤ T)
open RealMode
variable {z : ℕ → Window T}

abbrev Observations := Spectrum × (RealMode → ℕ → ℝ)

def observations (H : Cutoff ρ) (D ν A χ : ℝ) (φ : ℕ → ℕ) (z : ℕ → Window T)
    (x : Paths H T) : Observations :=
  (coeff H roughOrder (extend ht x 0),
    fun i n => obs ν A χ i (extend ht x) (values ht D φ 3 x) (z n))

theorem observation_injective (hν : 0 < ν) (hφ : StrictMono φ) (hz : DenseRange z) :
    InjOn (observations ht H D ν A χ φ z) (valid ht H M D φ) := by
  intro x hx y hy he
  have h₀ : extend ht x 0 = extend ht y 0 := coeff_injective H roughOrder (congrArg Prod.fst he)
  have he' := match_dense (ν := ν) (A := A) (χ := χ) hx.2 hy.2 ht h₀ hz fun i n =>
    congrFun (congrFun (congrArg Prod.snd he) i) n
  have ha := matching_paths hν ht hφ hx.2 hy.2 hx.1 hy.1 he'
  apply ContinuousMap.ext
  intro r
  rw [← at_window ht x,← at_window ht y]
  exact ha _ r.property

variable [MeasurableSpace (Paths H T)] [BorelSpace (Paths H T)]

theorem observation_meas (D ν A χ : ℝ) (φ : ℕ → ℕ) (z : ℕ → Window T) :
    Measurable (observations ht H D ν A χ φ z) := by
  have hm (t : ℝ) : Measurable (fun x : Paths H T => extend ht x t) :=
    (continuous_eval_const _).measurable
  refine Measurable.prodMk ((coeff_embedding H _).measurable.comp (hm 0))
    (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun n => ?_)
  have hv := (velocity_cont H ν A χ i).measurable.comp
    ((extend_joint (H := H) ht).prodMk (values_joint ht D φ 3))
  simp only [obs,intervalIntegral.integral_of_le (z n).property.1]
  exact (((mode_cont H i).measurable.comp (hm _)).sub
    ((mode_cont H i).measurable.comp (hm _))).sub
      hv.stronglyMeasurable.integral_prod_right'.measurable

end Kawasaki.Comparison

