import Kawasaki.InitialMultiplier

/-! Time-zero reweighting preserves the compensated product
without imposing any extra moments on the density. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {W S : Type} [m : MeasurableSpace W] [MeasurableSpace S]
    {P Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ}
    {X : W → S} {π₀ : ProbabilityMeasure S}

namespace InitialChange
variable (h : InitialChange Q P X π₀) (hm : Measurable[𝓕 0] X)
include h hm

theorem square_martingale (hT : 0 ≤ T) (hb : LinearBracket Q 𝓕 T M M c) :
    SquareMartingale P 𝓕 T M := by
  refine ⟨hb.left.zero,h.ac.ae_le hb.left.cont,
    h.onWindow hm hT hb.left.mart hb.left.zero ?_,fun _ ht => h.square hm hb ht⟩
  intro t ht
  have hx := (hb.left.mart.adapted ht le_rfl).mono (𝓕.le t) le_rfl
  exact ((memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mpr
    (h.square hm hb ht)).integrable (by norm_num)

theorem bracket (hT : 0 ≤ T) (hu : LinearBracket Q 𝓕 T M M a)
    (hv : LinearBracket Q 𝓕 T L L b) (hw : LinearBracket Q 𝓕 T M L c) :
    LinearBracket P 𝓕 T M L c := by
  have hl := h.square_martingale hm hT hu
  have hr := h.square_martingale hm hT hv
  refine ⟨hl,hr,h.onWindow hm hT hw.product ?_ ?_⟩
  · ext w; simp [corrected,hl.zero]
  intro t ht
  exact ((hl.lp ht).integrable_mul (hr.lp ht)).sub (integrable_const (t*c))

end InitialChange

theorem probability_limit_ac {E : Type} [MetricSpace E] {U : ℕ → W → E} {V : W → E}
    (ha : P ≪ Q) (ht : TendstoInMeasure Q U atTop V) :
    TendstoInMeasure P U atTop V := by
  have hi : (∫⁻ w, P.rnDeriv Q w ∂Q) ≠ ∞ := by
    rw [Measure.lintegral_rnDeriv ha,measure_univ]; exact ENNReal.one_ne_top
  rw [tendstoInMeasure_iff_dist] at ht ⊢
  intro ε hε
  let A (j : ℕ) := {w | ε ≤ dist (U j w) (V w)}
  have he := tendsto_setLIntegral_zero hi (s := A) (l := atTop) (ht ε hε)
  apply he.congr
  intro n
  exact (withDensity_apply' (μ := Q) (P.rnDeriv Q) (A n)).symm.trans
    (congrArg (fun μ : Measure W => μ (A n)) (Measure.withDensity_rnDeriv_eq _ _ ha))

end Kawasaki

