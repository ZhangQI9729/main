import Kawasaki.EnergyClopen

/-! Uniqueness among all finite invariant measures after normalization. -/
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

theorem constant_density [IsFiniteMeasure η] [IsFiniteMeasure ξ] [ξ.IsOpenPosMeasure]
    (hη : κ ∘ₘ η = η) (hξ : κ ∘ₘ ξ = ξ) (ha : η ≪ ξ) (hc : SetFeller κ) :
    ∃ c : ℝ, ∀ f : Phase → ℝ, (∫ x, f x ∂η) = c * ∫ x, f x ∂ξ := by
  have he : ∀ᵐ x ∂ξ, ∀ q : ℚ, (q : ℝ) < density η ξ x ↔ ∀ᵐ y ∂ξ, (q : ℝ) < density η ξ y := by
    apply ae_all_iff.mpr
    intro q
    have hq := clopen_const hc (above_meas η ξ q) (invariant_indicator hη hξ ha q)
    rcases eventuallyConst_set.mp hq with h|h
    · exact h.mono fun _ hx => ⟨fun _ => h,fun _ => hx⟩
    filter_upwards [h] with x hx
    refine ⟨fun ht => (hx ht).elim,fun hh => ?_⟩
    obtain ⟨y,hy,hy'⟩ := (Measure.dense_of_ae (h.and hh)).nonempty
    exact (hy hy').elim
  obtain ⟨z,hz⟩ := (Measure.dense_of_ae he).nonempty
  have hd : ∀ᵐ x ∂ξ, density η ξ x = density η ξ z := by
    filter_upwards [he] with x hx
    have ha (q : ℚ) := (hx q).trans (hz q).symm
    apply le_antisymm
    · by_contra! h
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
      exact hq.not_ge ((ha q).mp hq').le
    by_contra! h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    exact hq.not_ge ((ha q).mpr hq').le
  refine ⟨density η ξ z,fun f => ?_⟩
  rw [← integral_rnDeriv_smul ha,← integral_const_mul]
  exact integral_congr_ae (hd.mono fun _ hx => congrArg (· * _) hx)

theorem unique_finite [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : κ ∘ₘ μ = μ) (hc : SetFeller κ) : UniqueFinite κ μ := by
  intro η hη hi
  let ξ := μ + η
  have hm : μ ≪ ξ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have ha : η ≪ ξ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  haveI : ξ.IsOpenPosMeasure := by
    constructor
    exact fun U ho hu => (hm.pos_mono (ho.measure_pos μ hu)).ne'
  have he : κ ∘ₘ ξ = ξ := by rw [show ξ = μ+η from rfl,Measure.comp_add,hμ,hi]
  obtain ⟨b,hb⟩ := constant_density hμ he hm hc
  obtain ⟨c,hc⟩ := constant_density hi he ha hc
  have hb' := hb (fun _ => 1)
  have hc' := hc (fun _ => 1)
  simp only [integral_const,smul_eq_mul,mul_one,probReal_univ] at hb' hc'
  haveI : IsFiniteMeasure (η univ • μ) := μ.smul_finite (measure_ne_top _ _)
  apply law_ext
  intro f
  rw [integral_smul_measure,smul_eq_mul,hb,hc,← measureReal_def,hc']
  linear_combination c * (∫ x, f x ∂ξ) * hb'

end Kawasaki.Energy

