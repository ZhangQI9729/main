import Kawasaki.EnergyLevel

/-! Full support and connectedness eliminate nonconstant invariant indicators. -/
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

theorem invariant_indicator [IsFiniteMeasure η] [IsFiniteMeasure ξ]
    (hη : κ ∘ₘ η = η) (hξ : κ ∘ₘ ξ = ξ) (ha : η ≪ ξ) (r : ℝ) :
    hit κ (above η ξ r) =ᵐ[ξ] (above η ξ r).indicator 1 := by
  let S := above η ξ r
  have hs := above_meas η ξ r
  have hi : Integrable (density η ξ) ξ := Measure.integrable_toReal_rnDeriv
  have hn (x) : 0 ≤ (density η ξ x - r) * gap κ S x := by
    have hu := hit_unit κ S x
    unfold gap
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,Pi.one_apply]
      exact mul_nonneg (sub_nonneg.mpr (le_of_lt hx)) (sub_nonneg.mpr hu.2)
    rw [indicator_of_notMem hx]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_gt hx)) (sub_nonpos.mpr hu.1)
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (f := fun x => (density η ξ x - r) * gap κ S x) (ae_of_all _ hn)
    ((hi.sub (integrable_const r)).mul_bdd (gap_meas hs).aestronglyMeasurable
      (ae_of_all _ (gap_bound κ S)))).mp (weighted_gap hη hξ ha hs r)
  have hg : 0 ≤ᵐ[ξ] -gap κ S := by
    filter_upwards [he] with x hx
    rw [Pi.zero_apply,Pi.neg_apply,neg_nonneg]
    by_cases hm : x ∈ S
    · exact ((mul_eq_zero.mp hx).resolve_left (sub_pos.mpr (show r < density η ξ x from hm)).ne').le
    rw [gap,indicator_of_notMem hm,sub_nonpos]
    exact (hit_unit κ S x).1
  have hz := (integral_eq_zero_iff_of_nonneg_ae hg (gap_int hs).neg).mp (by
    simp only [Pi.neg_apply,integral_neg]
    exact neg_eq_zero.mpr (gap_mean hξ hs))
  filter_upwards [hz] with x hx
  exact (sub_eq_zero.mp (neg_eq_zero.mp hx)).symm

omit [IsMarkovKernel κ] in
theorem clopen_const [ξ.IsOpenPosMeasure] (hc : SetFeller κ) (hs : MeasurableSet S)
    (he : hit κ S =ᵐ[ξ] S.indicator 1) : EventuallyConst S (ae ξ) := by
  have hd : ∀ᵐ x ∂ξ, hit κ S x = 0 ∨ hit κ S x = 1 := by
    filter_upwards [he] with x hx
    by_cases h : x ∈ S <;> simp [hx,h]
  have hh := (isClosed_eq (hc S hs) (continuous_const (y := (0:ℝ)))).union
    (isClosed_eq (hc S hs) (continuous_const (y := (1:ℝ))))
  have hfull (x) : hit κ S x = 0 ∨ hit κ S x = 1 :=
    hh.closure_subset (Measure.dense_of_ae hd x)
  have hv : IsClopen {x | hit κ S x = 1} := by
    refine ⟨isClosed_eq (hc S hs) continuous_const,?_⟩
    have ha : {x | hit κ S x = 1} = {x | hit κ S x = 0}ᶜ := by
      ext x
      rcases hfull x with h|h <;> simp [h]
    rw [ha]
    exact (isClosed_eq (hc S hs) continuous_const).isOpen_compl
  rw [eventuallyConst_set]
  rcases isClopen_iff.mp hv with h|h
  · right
    filter_upwards [he] with x hx hx'
    have hu : x ∈ {x | hit κ S x = 1} := hx.trans (indicator_of_mem hx' _)
    rw [h] at hu
    exact hu
  left
  filter_upwards [he] with x hx
  have hu : hit κ S x = 1 := show x ∈ {x | hit κ S x = 1} by rw [h]; exact mem_univ _
  by_contra hn
  rw [indicator_of_notMem hn,hu] at hx
  exact one_ne_zero hx

end Kawasaki.Energy

