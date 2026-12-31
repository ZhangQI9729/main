import Kawasaki.Representatives
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! §2, normalization of the sampled interaction. The mesh γ can be any real
sequence, with γ → 0 and γN → ∞. No reciprocal-integer hypothesis is used. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
abbrev Plane := ℝ × ℝ

def samplePoint (γ : ℝ) (z : Frequency) : Plane := (γ*z.1, γ*z.2)
def cellIndex (γ : ℝ) (x : Plane) : Frequency := (⌊x.1/γ⌋, ⌊x.2/γ⌋)

def sampleCell (γ : ℝ) (z : Frequency) : Set Plane :=
  Ico (γ*(z.1:ℝ)) (γ*((z.1:ℝ)+1)) ×ˢ Ico (γ*(z.2:ℝ)) (γ*((z.2:ℝ)+1))

def stepGrid (N : ℕ) (γ : ℝ) (F : Plane → ℝ) (x : Plane) :=
  ∑ y : Grid N, (sampleCell γ (centered y)).indicator
    (fun _ => F (samplePoint γ (centered y))) x

def gridMass (N : ℕ) (γ : ℝ) (F : Plane → ℝ) :=
  γ^2 * ∑ y : Grid N, F (samplePoint γ (centered y))

variable {N : ℕ} {γ : ℝ}

theorem cell_measurable (γ : ℝ) (z : Frequency) : MeasurableSet (sampleCell γ z) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem cell_volume (γ : ℝ) (z : Frequency) :
    volume (sampleCell γ z) = ENNReal.ofReal γ * ENNReal.ofReal γ := by
  rw [sampleCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  ring_nf

theorem cell_mem (hγ : 0 < γ) (x : Plane) (z : Frequency) :
    x ∈ sampleCell γ z ↔ cellIndex γ x = z := by
  rcases z with ⟨z₁,z₂⟩
  simp only [sampleCell, mem_prod, mem_Ico, cellIndex, Prod.mk.injEq, Int.floor_eq_iff,
    le_div_iff₀' hγ, div_lt_iff₀' hγ]

open scoped Classical in
theorem stepGrid_eq (hγ : 0 < γ) (F : Plane → ℝ) (x : Plane) :
    stepGrid N γ F x = if InBox N (cellIndex γ x) then
      F (samplePoint γ (cellIndex γ x)) else 0 := by
  classical
  unfold stepGrid
  split
  · rename_i h
    rw [Finset.sum_eq_single (index N (cellIndex γ x))]
    · simp only [centered_index h, indicator_of_mem ((cell_mem hγ _ _).mpr rfl)]
    · intro y _ hy
      apply indicator_of_notMem
      rw [cell_mem hγ]
      exact fun he => hy (by rw [he, centered_cast])
    · simp
  · rename_i h
    refine Finset.sum_eq_zero fun y _ => indicator_of_notMem ?_ _
    rw [cell_mem hγ]
    exact fun he => h (he.symm ▸ centered_mem y)

theorem cell_integrable (γ : ℝ) (z : Frequency) (a : ℝ) :
    Integrable ((sampleCell γ z).indicator (fun _ => a)) := by
  apply (integrable_indicator_iff (cell_measurable _ _)).mpr
  exact integrableOn_const (by rw [cell_volume γ]; finiteness)

theorem stepGrid_integral (N : ℕ) (hγ : 0 < γ) (F : Plane → ℝ) :
    (∫ x, stepGrid N γ F x) = gridMass N γ F := by
  unfold stepGrid gridMass
  rw [integral_finset_sum _ (fun _ _ => cell_integrable γ _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_indicator_const _ (cell_measurable _ _), measureReal_def, cell_volume γ,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ.le, smul_eq_mul, sq]

theorem sample_dist (hγ : 0 < γ) (x : Plane) :
    dist (samplePoint γ (cellIndex γ x)) x ≤ γ := by
  have h := (cell_mem hγ x (cellIndex γ x)).mpr rfl
  change _ ∈ Ico _ _ ×ˢ Ico _ _ at h
  obtain ⟨⟨hx1,hx2⟩,⟨hy1,hy2⟩⟩ := h
  simp only [samplePoint, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le]
  constructor <;> constructor <;> linarith

theorem sample_in_box {x : Plane} (hγ : 0 < γ)
    (hx : ‖x‖ ≤ γ*N) : InBox N (cellIndex γ x) := by
  have h (z : ℝ) (hz : |z| ≤ γ*N) : (⌊z/γ⌋ : ℤ).natAbs ≤ N := by
    have hlo : -(N:ℤ) ≤ ⌊z/γ⌋ := by
      rw [Int.le_floor, le_div_iff₀' hγ]
      push_cast
      linarith [(abs_le.mp hz).1]
    have hhi : ⌊z/γ⌋ ≤ (N:ℤ) := by
      rw [Int.floor_le_iff, div_lt_iff₀' hγ]
      push_cast
      linarith [(abs_le.mp hz).2]
    omega
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hx
  exact ⟨h _ hx.1, h _ hx.2⟩

theorem stepGrid_limit {size : ℕ → ℕ} {g : ℕ → ℝ} (hg : ∀ n, 0 < g n)
    (h0 : Tendsto g atTop (𝓝 0))
    (hs : Tendsto (fun n => g n * size n) atTop atTop)
    {F : Plane → ℝ} (hc : Continuous F) (x : Plane) :
    Tendsto (fun n => stepGrid (size n) (g n) F x) atTop (𝓝 (F x)) := by
  have ht : Tendsto (fun n => samplePoint (g n) (cellIndex (g n) x)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => sample_dist (hg n) x) h0
  refine ((hc.tendsto x).comp ht).congr' ?_
  filter_upwards [hs.eventually (eventually_ge_atTop ‖x‖)] with n hn
  rw [stepGrid_eq (hg n), if_pos (sample_in_box (hg n) hn)]
  rfl

theorem gridMass_limit {size : ℕ → ℕ} {g : ℕ → ℝ} (hg : ∀ n, 0 < g n)
    (h0 : Tendsto g atTop (𝓝 0))
    (hs : Tendsto (fun n => g n * size n) atTop atTop)
    {F : Plane → ℝ} (hc : Continuous F) {R : ℝ} (hr : ∀ x, F x ≠ 0 → ‖x‖ ≤ R) :
    Tendsto (fun n => gridMass (size n) (g n) F) atTop (𝓝 (∫ x, F x)) := by
  let S := Metric.closedBall (0:Plane) (R+1)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Plane) R).exists_bound_of_continuousOn
    hc.continuousOn
  let B := S.indicator (fun _ => |C|)
  have hB : Integrable B := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (isCompact_closedBall (0:Plane) (R+1)).measure_lt_top.ne)
  have hb : ∀ᶠ n in atTop, ∀ᵐ x ∂volume, ‖stepGrid (size n) (g n) F x‖ ≤ B x := by
    filter_upwards [h0.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
    refine ae_of_all _ fun x => ?_
    have hn' : g n < 1 := hn
    have hpos : 0 ≤ B x := indicator_nonneg (fun _ _ => abs_nonneg _) _
    by_cases hz : stepGrid (size n) (g n) F x = 0
    · rwa [hz, norm_zero]
    rw [stepGrid_eq (hg n)] at hz ⊢
    split
    · rename_i h
      rw [if_pos h] at hz
      let y := samplePoint (g n) (cellIndex (g n) x)
      have hy : ‖y‖ ≤ R := hr _ hz
      have hxy : dist x y ≤ g n := by rw [dist_comm]; exact sample_dist (hg n) x
      have hx : x ∈ S := by
        unfold S
        rw [Metric.mem_closedBall]
        exact (dist_triangle x y 0).trans (by rw [dist_zero_right]; linarith)
      unfold B
      rw [indicator_of_mem hx]
      exact (hC y (by rwa [Metric.mem_closedBall, dist_zero_right])).trans (le_abs_self _)
    · rw [norm_zero]; exact hpos
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable
      (stepGrid (size n) (g n) F) volume :=
    Eventually.of_forall fun n =>
      (integrable_finset_sum _ (fun _ _ => cell_integrable (g n) _ _)).aestronglyMeasurable
  have ht := tendsto_integral_filter_of_dominated_convergence B hmeas hb hB
    (ae_of_all _ fun x => stepGrid_limit hg h0 hs hc x)
  exact ht.congr' (Eventually.of_forall fun n => stepGrid_integral (size n) (hg n) F)

end Kawasaki

