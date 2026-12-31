import Kawasaki.VanishingWeight

/-! Uniform integrability of quadratic sums. The identity
∑(ΔM)² = M(b)² − M(a)² − 2∑ Mᵢ ΔMᵢ avoids fourth moments. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
open JumpSystem Finset

def meshInc (M : ℝ → W → ℝ) (a b : ℝ) (n i : ℕ) :=
  inc M (node a b n i) (node a b n (i+1))

def leftSum (M : ℝ → W → ℝ) (a b : ℝ) (n : ℕ) :=
  meshIntegral M (fun i => M (node a b n i)) a b n

def squareSum (M : ℝ → W → ℝ) (a b : ℝ) (n : ℕ) (w : W) :=
  ∑ i ∈ Finset.range (n+1), (meshInc M a b n i w)^2

omit [MeasurableSpace W] in
theorem squareSum_identity (M : ℝ → W → ℝ) (a b : ℝ) (n : ℕ) (w : W) :
    squareSum M a b n w = (M b w)^2 - (M a w)^2 - 2 * leftSum M a b n w := by
  have he (i) : (meshInc M a b n i w)^2 =
      ((M (node a b n (i+1)) w)^2 - (M (node a b n i) w)^2) -
      2*meshTerm M (fun i => M (node a b n i)) a b n i w := by
    unfold meshInc meshTerm inc; ring
  unfold squareSum leftSum meshIntegral
  simp_rw [he]
  rw [sum_sub_distrib,sum_range_sub (fun i => (M (node a b n i) w)^2),
    node_final,node_zero,← mul_sum]

namespace LinearBracket
variable (h : LinearBracket P 𝓕 T M M c) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
include h ha hab hb

theorem leftSum_bound (n : ℕ) :
    MemLp (leftSum M a b n) 2 P ∧
    (∫ w, (leftSum M a b n w)^2 ∂P) ≤ (b-a)*b*c^2 := by
  have hn (i) (hi : i ∈ Finset.range (n+1)) : node a b n i ∈ Icc 0 T := by
    obtain ⟨hl,hm,hr⟩ := node_bounds hab hi
    exact ⟨ha.trans hl,hm.trans (hr.trans hb)⟩
  have he := h.mesh_bound ha hab hb n (B := fun i => M (node a b n i))
    (fun i hi => h.left.mart.adapted (hn i hi) le_rfl) (fun i hi => h.left.square _ (hn i hi))
  refine ⟨he.1,he.2.trans ?_⟩
  rw [sum_mul]
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), b * gap a b n * c^2 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨_,hm,hr⟩ := node_bounds hab hi
      rw [h.second (hn i hi),show node a b n i*c*(gap a b n*c) = node a b n i*gap a b n*c^2 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hm.trans hr)
        (gap_nonneg hab _)) (sq_nonneg _)
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,gap,Nat.cast_add,Nat.cast_one]
      field_simp

omit [IsProbabilityMeasure P] in
theorem squareSum_integrable (n : ℕ) : Integrable (squareSum M a b n) P :=
  integrable_finset_sum _ fun i hi => by
    obtain ⟨hl,hm,hr⟩ := node_bounds hab hi
    exact (h.left.inc_lp (ha.trans hl) hm (hr.trans hb)).integrable_sq

theorem squareSum_vanish {g : ℕ → W → ℝ} {K : ℝ} (hg : ∀ n, Measurable (g n))
    (hu : ∀ n w, |g n w| ≤ K) (ht : ∀ᵐ w ∂P, Tendsto (fun n => g n w) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, |g n w| * squareSum M a b n w ∂P) atTop (𝓝 0) := by
  let Z := leftSum M a b
  let F := fun w => (M b w)^2 - (M a w)^2
  have hi : Integrable F P :=
    (h.left.square b ⟨ha.trans hab,hb⟩).sub (h.left.square a ⟨ha,hab.trans hb⟩)
  have hl := (vanishing_L1 hg hu ht hi).add ((vanishing_L2 hg hu ht
    (Z := Z) (fun n => (h.leftSum_bound ha hab hb n).1)
    (fun n => (h.leftSum_bound ha hab hb n).2)).const_mul 2)
  rw [mul_zero,add_zero] at hl
  refine squeeze_zero (fun n => integral_nonneg fun w => mul_nonneg (abs_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)) (fun n => ?_) hl
  have hp (A : W → ℝ) (hA : Integrable A P) : Integrable (fun w => |g n w| * A w) P :=
    hA.bdd_mul (continuous_abs.measurable.comp (hg n)).aestronglyMeasurable (c := K)
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs,abs_abs]; exact hu n w)
  have hx := hp _ hi.abs
  have hy := hp _ ((h.leftSum_bound ha hab hb n).1.integrable (by norm_num)).abs
  rw [← integral_const_mul,← integral_add hx (hy.const_mul 2)]
  apply integral_mono (hp _ (h.squareSum_integrable ha hab hb n)) (hx.add (hy.const_mul 2))
  intro w
  simp only [Pi.add_apply,squareSum_identity]
  change |g n w| * (F w - 2 * Z n w) ≤ |g n w| * |F w| + 2*(|g n w| * |Z n w|)
  rw [mul_left_comm 2,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (F w), neg_le_abs (Z n w)])
    (abs_nonneg _)

end LinearBracket
end Kawasaki
