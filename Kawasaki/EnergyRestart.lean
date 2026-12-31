import Kawasaki.EnergyFlow

/-! Brownian increments after a deterministic time with the shifted filtration. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
variable {W : Type} [mW : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ mW} {s t T r u c : ℝ} {X Y : ℝ → W → ℝ} {S : Set W}
    {B : RealMode → ℝ → W → ℝ} {v : RealMode → ℝ}

def after (𝓕 : Filtration ℝ mW) (s : ℝ) : Filtration ℝ mW :=
  ⟨fun t => 𝓕 (s+t),fun _ _ h => 𝓕.mono (by gcongr),fun _ => 𝓕.le _⟩

def restart (s : ℝ) (X : ℝ → W → ℝ) (t : ℝ) := inc X s (s+t)

theorem shift_mem (hs : 0 ≤ s) (ht : t ∈ Icc 0 T) :
    s+t ∈ Icc 0 (s+T) := ⟨add_nonneg hs ht.1,add_le_add_right ht.2 _⟩

omit mW in
theorem restart_zero (s : ℝ) (X : ℝ → W → ℝ) : restart s X 0 = 0 := by
  ext w; simp [restart,inc]

theorem restart_square (hs : 0 ≤ s) (ht : 0 ≤ T) (h : SquareMartingale P 𝓕 (s+T) X) :
    SquareMartingale P (after 𝓕 s) T (restart s X) := by
  have hv : s ∈ Icc 0 (s+T) := ⟨hs,le_add_of_nonneg_right ht⟩
  refine ⟨restart_zero _ _,?_,martingale_window ht (restart_zero _ _) ?_ ?_ ?_,?_⟩
  · filter_upwards [h.cont] with w hw
    exact (hw.comp (continuous_const.add continuous_id).continuousOn
      (fun _ hr => shift_mem hs hr)).sub continuousOn_const
  · intro r hr
    exact (h.mart.adapted (shift_mem hs hr) le_rfl).sub
      (h.mart.adapted hv (le_add_of_nonneg_right hr.1))
  · intro r hr
    exact (h.mart.integrable (shift_mem hs hr)).sub (h.mart.integrable hv)
  · intro r u hr hru hu S hS
    have hru' : s+r ≤ s+u := by gcongr
    have hx := shift_mem hs (show r ∈ Icc 0 T from ⟨hr,hru.trans hu⟩)
    have hy := shift_mem hs (show u ∈ Icc 0 T from ⟨hr.trans hru,hu⟩)
    simp only [restart,inc]
    rw [integral_sub (h.mart.integrable hx).integrableOn (h.mart.integrable hv).integrableOn,
      integral_sub (h.mart.integrable hy).integrableOn (h.mart.integrable hv).integrableOn,
      h.mart.eq hx.1 hru' hy.2 hS]
  · intro r hr
    exact (h.inc_lp hs (le_add_of_nonneg_right hr.1) (shift_mem hs hr).2).integrable_sq

theorem set_orthogonal (h : SquareMartingale P 𝓕 T Y) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) {F : W → ℝ} (hf : Measurable[𝓕 s] F) (hi : MemLp F 2 P)
    (hS : MeasurableSet[𝓕 s] S) :
    (∫ w in S, F w * inc Y s t w ∂P) = 0 := by
  have hm := 𝓕.le s _ hS
  rw [← integral_indicator hm]
  simp only [indicator_mul_left]
  exact h.orthogonal hs hst ht (hf.indicator hS) (hi.indicator hm)

end Kawasaki.Energy

