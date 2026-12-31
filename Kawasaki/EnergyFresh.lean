import Kawasaki.EnergyRestart

/-! The new noise has the original law and is independent of the full past. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
variable {W : Type} [mW : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ mW} {s t T r u c : ℝ} {X Y : ℝ → W → ℝ} {S : Set W}
    {B : RealMode → ℝ → W → ℝ} {v : RealMode → ℝ}

theorem restart_bracket (hs : 0 ≤ s) (ht : 0 ≤ T) (h : LinearBracket P 𝓕 (s+T) X Y c) :
    LinearBracket P (after 𝓕 s) T (restart s X) (restart s Y) c := by
  have hx := restart_square hs ht h.left
  have hy := restart_square hs ht h.right
  let N := corrected (restart s X) (restart s Y) c
  have hi (r : ℝ) (hr : r ∈ Icc 0 T) : Integrable (N r) P :=
    ((hx.lp hr).integrable_mul (hy.lp hr)).sub (integrable_const _)
  refine ⟨hx,hy,martingale_window ht ?_ ?_ hi ?_⟩
  · ext w; simp [corrected,restart_zero]
  · intro r hr
    exact ((hx.mart.adapted hr le_rfl).mul (hy.mart.adapted hr le_rfl)).sub measurable_const
  intro r u hr hru hu S hS
  have hr' : r ∈ Icc 0 T := ⟨hr,hru.trans hu⟩
  have hu' : u ∈ Icc 0 T := ⟨hr.trans hru,hu⟩
  have hv : s ∈ Icc 0 (s+T) := ⟨hs,le_add_of_nonneg_right ht⟩
  have hp := (shift_mem hs hr').1
  have hq := (shift_mem hs hu').2
  have hl : s+r ≤ s+u := by gcongr
  have hm := h.left.mart.adapted hv (le_add_of_nonneg_right hr)
  have hn := h.right.mart.adapted hv (le_add_of_nonneg_right hr)
  have he (w) : N u w - N r w = inc (corrected X Y c) (s+r) (s+u) w -
      X s w * inc Y (s+r) (s+u) w - Y s w * inc X (s+r) (s+u) w := by
    simp only [N,corrected,restart,inc]; ring
  have ha := (h.product.inc_integrable hp hl hq).integrableOn (s := S)
  have hb := ((h.left.lp hv).integrable_mul (h.right.inc_lp hp hl hq)).integrableOn (s := S)
  have hd := ((h.right.lp hv).integrable_mul (h.left.inc_lp hp hl hq)).integrableOn (s := S)
  change (∫ w in S, N r w ∂P) = ∫ w in S, N u w ∂P
  rw [← sub_eq_zero,← neg_eq_zero,neg_sub,← integral_sub (hi u hu').integrableOn
    (hi r hr').integrableOn]
  simp_rw [he]
  erw [integral_sub (ha.sub hb) hd,integral_sub ha hb]
  simp only [Pi.mul_apply]
  rw [
    set_orthogonal h.right hp hl hq hm (h.left.lp hv) hS,
    set_orthogonal h.left hp hl hq hn (h.right.lp hv) hS,sub_zero,sub_zero]
  unfold inc
  rw [integral_sub (h.product.integrable (shift_mem hs hu')).integrableOn
    (h.product.integrable (shift_mem hs hr')).integrableOn,h.product.eq hp hl hq hS,sub_self]

def future (s : ℝ) (B : RealMode → ℝ → W → ℝ) := fun i => restart s (B i)

theorem future_bracket (hs : 0 ≤ s) (ht : 0 ≤ T) (h : DiagonalBracket P 𝓕 (s+T) B v) :
    DiagonalBracket P (after 𝓕 s) T (future s B) v :=
  ⟨fun i => restart_bracket hs ht (h.diag i),fun i j hij => restart_bracket hs ht (h.off i j hij)⟩

theorem future_indep (hs : 0 ≤ s) (ht : 0 ≤ T) (h : DiagonalBracket P 𝓕 (s+T) B v)
    {E : Type} [MeasurableSpace E] {Z : W → E} (hz : Measurable[𝓕 s] Z) :
    IndepFun Z (noisePath ht (future s B)) P := by
  have hz' : Measurable[(after 𝓕 s) 0] Z := by change Measurable[𝓕 (s+0)] _; rwa [add_zero]
  exact ((future_bracket hs ht h).independent_initial hz').comp measurable_id (collectNoise_meas ht)

end Kawasaki.Energy

