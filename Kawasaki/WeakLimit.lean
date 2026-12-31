import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Weak limits on varying sample spaces and a version of the continuous
mapping theorem requiring measurability only of the composed variables. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace Kawasaki

def probLaw {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → E} (hm : Measurable Y) :
    ProbabilityMeasure E := ⟨μ.map Y,Measure.isProbabilityMeasure_map hm.aemeasurable⟩

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type} [MeasurableSpace Ω']
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {P : Measure Ω'} [IsProbabilityMeasure P]
    {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ∀ n, Ω n → E} {Y : Ω' → E}

structure WeakLimit (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → E) (P : Measure Ω') [IsProbabilityMeasure P] (Y : Ω' → E) : Prop where
  meas : ∀ n, Measurable (X n)
  limit : Measurable Y
  tendsto : Tendsto (fun n => probLaw (μ n) (meas n)) atTop (𝓝 (probLaw P limit))

namespace WeakLimit
theorem integral (h : WeakLimit μ X P Y) (F : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, F (X n w) ∂μ n) atTop (𝓝 (∫ w, F (Y w) ∂P)) := by
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto F
  change Tendsto (fun n => ∫ x, F x ∂(μ n).map (X n)) atTop (𝓝 (∫ x, F x ∂P.map Y)) at ht
  rw [integral_map h.limit.aemeasurable F.continuous.aestronglyMeasurable] at ht
  exact ht.congr' (Eventually.of_forall fun n =>
    integral_map (h.meas n).aemeasurable F.continuous.aestronglyMeasurable)

theorem subseq (h : WeakLimit μ X P Y) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    WeakLimit (Ω := fun n => Ω (φ n)) (fun n => μ (φ n)) (fun n => X (φ n)) P Y :=
  ⟨fun n => h.meas (φ n),h.limit,h.tendsto.comp hφ⟩

variable [HasOuterApproxClosed E]

theorem on_open (h : WeakLimit μ X P Y) {U : Set E} (hu : IsOpen U) :
    P (Y ⁻¹' U) ≤ liminf (fun n => μ n (X n ⁻¹' U)) atTop := by
  have ht := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hu
  change P.map Y U ≤ liminf (fun n => (μ n).map (X n) U) atTop at ht
  rw [Measure.map_apply h.limit hu.measurableSet] at ht
  exact ht.trans (liminf_le_liminf (Eventually.of_forall fun n =>
    (Measure.map_apply (h.meas n) hu.measurableSet).le))

theorem open_bound (h : WeakLimit μ X P Y) {U : Set E} (hu : IsOpen U)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ᶠ n in atTop, (μ n).real (X n ⁻¹' U) ≤ b) :
    P.real (Y ⁻¹' U) ≤ b := by
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).mp
  refine (h.on_open hu).trans (liminf_le_of_le (h := ?_))
  intro c hc
  obtain ⟨n,hc',hn⟩ := (hc.and he).exists
  exact hc'.trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).mpr hn)

theorem support (h : WeakLimit μ X P Y) {A : Set E} (ha : ∀ n w, X n w ∈ A) :
    ∀ᵐ w ∂P, Y w ∈ closure A := by
  apply ae_iff.mpr
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  refine le_antisymm (h.open_bound isClosed_closure.isOpen_compl le_rfl ?_) measureReal_nonneg
  apply Eventually.of_forall
  intro n
  have he : X n ⁻¹' (closure A)ᶜ = ∅ :=
    eq_empty_of_forall_notMem fun w hw => hw (subset_closure (ha n w))
  rw [he,measureReal_empty]

theorem mapping {D : Type} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    (h : WeakLimit μ X P Y) (f : E → D)
    {A : ∀ n, Ω n → D} {B : Ω' → D} (ha : ∀ n, Measurable (A n)) (hb : Measurable B)
    (he : ∀ᶠ n in atTop, ∀ᵐ w ∂μ n, A n w = f (X n w))
    (he' : ∀ᵐ w ∂P, B w = f (Y w)) (hc : ∀ᵐ w ∂P, ContinuousAt f (Y w)) :
    WeakLimit μ A P B := by
  refine ⟨ha,hb,tendsto_of_forall_isOpen_le_liminf_nat' (fun U hu => ?_)⟩
  change P.map B U ≤ liminf (fun n => (μ n).map (A n) U) atTop
  rw [Measure.map_apply hb hu.measurableSet]
  refine le_trans ?_ ((h.on_open (isOpen_interior (s := f ⁻¹' U))).trans (liminf_le_liminf ?_))
  · apply measure_mono_ae
    filter_upwards [he',hc] with w hw hc' using fun hw' =>
      mem_interior_iff_mem_nhds.mpr (hc' (hu.mem_nhds (hw ▸ (show B w ∈ U from hw'))))
  filter_upwards [he] with n hn
  rw [Measure.map_apply (ha n) hu.measurableSet]
  apply measure_mono_ae
  filter_upwards [hn] with w hw
  intro hw'
  show A n w ∈ U
  rw [hw]
  exact interior_subset (s := f ⁻¹' U) hw'

end WeakLimit
end Kawasaki
