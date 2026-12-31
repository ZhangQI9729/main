import Kawasaki.WeightedSquare
import Kawasaki.UniformTimes

/-! Discrete isometry bound on uniform time partitions for arbitrary
predictable square-integrable multipliers. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
open Finset JumpSystem

omit [IsProbabilityMeasure P] in
theorem orthogonal_sum {J : Finset ℕ} {F : ℕ → W → ℝ}
    (hi : ∀ i ∈ J, MemLp (F i) 2 P)
    (ho : ∀ i ∈ J, ∀ j ∈ J, i < j → (∫ w, F i w * F j w ∂P) = 0) :
    (∫ w, (∑ i ∈ J, F i w)^2 ∂P) = ∑ i ∈ J, ∫ w, (F i w)^2 ∂P := by
  have hp (i) (hi' : i ∈ J) (j) (hj : j ∈ J) :
      Integrable (fun w => F i w * F j w) P := (hi i hi').integrable_mul (hi j hj)
  simp only [sq,sum_mul_sum]
  rw [integral_finset_sum _ (fun i hi' => integrable_finset_sum _ (hp i hi'))]
  refine sum_congr rfl fun i hi' => ?_
  rw [integral_finset_sum _ (hp i hi'),sum_eq_single_of_mem i hi']
  intro j hj hji
  rcases hji.lt_or_gt with hlt|hlt
  · simp_rw [mul_comm (F i _)]
    exact ho j hj i hi' hlt
  exact ho i hi' j hj hlt

def meshTerm (M : ℝ → W → ℝ) (B : ℕ → W → ℝ) (a b : ℝ) (n i : ℕ) (w : W) :=
  B i w * inc M (node a b n i) (node a b n (i+1)) w

def meshIntegral (M : ℝ → W → ℝ) (B : ℕ → W → ℝ) (a b : ℝ) (n : ℕ) (w : W) :=
  ∑ i ∈ Finset.range (n+1), meshTerm M B a b n i w

namespace LinearBracket
variable (h : LinearBracket P 𝓕 T M M c)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
include h ha hab hb

theorem mesh_bound (n : ℕ) {B : ℕ → W → ℝ}
    (hm : ∀ i ∈ Finset.range (n+1), Measurable[𝓕 (node a b n i)] (B i))
    (hi : ∀ i ∈ Finset.range (n+1), Integrable (fun w => B i w ^ 2) P) :
    MemLp (meshIntegral M B a b n) 2 P ∧
    (∫ w, (meshIntegral M B a b n w)^2 ∂P) ≤
      (∑ i ∈ Finset.range (n+1), ∫ w, B i w ^ 2 ∂P) * (gap a b n * c) := by
  let G := meshTerm M B a b n
  have hu (i) (h' : i ∈ Finset.range (n+1)) : MemLp (G i) 2 P ∧
      (∫ w, (G i w)^2 ∂P) ≤ (∫ w, B i w ^ 2 ∂P) * (gap a b n*c) := by
    obtain ⟨hl,hm',hr⟩ := node_bounds hab h'
    rw [← node_sub a b n i]
    exact h.weight_sq (ha.trans hl) hm' (hr.trans hb) (hm i h') (hi i h')
  have hG (i) (hi : i ∈ Finset.range (n+1)) :
      Measurable[𝓕 (node a b n (i+1))] (G i) := by
    obtain ⟨hl,hm',hr⟩ := node_bounds hab hi
    exact ((hm i hi).mono (𝓕.mono hm') le_rfl).mul
      (h.left.mart.inc_meas (ha.trans hl) hm' (hr.trans hb))
  have ho (i) (hi : i ∈ Finset.range (n+1)) (j) (hj : j ∈ Finset.range (n+1))
      (hij : i < j) : (∫ w, G i w * G j w ∂P) = 0 := by
    obtain ⟨hl,hm',hr⟩ := node_bounds hab hj
    have hx := (hG i hi).mono (𝓕.mono (node_mono hab n (show i+1 ≤ j from hij))) le_rfl
    have he (w) : G i w * G j w =
        (G i w * B j w)*inc M (node a b n j) (node a b n (j+1)) w := (mul_assoc _ _ _).symm
    simp_rw [he]
    apply h.left.mart.weighted (ha.trans hl) hm' (hr.trans hb) (hx.mul (hm j hj))
    simp_rw [← he]
    exact (hu i hi).1.integrable_mul (hu j hj).1
  refine ⟨memLp_finset_sum _ (fun i hi => (hu i hi).1),?_⟩
  unfold meshIntegral
  rw [orthogonal_sum (fun i hi => (hu i hi).1) ho,sum_mul]
  exact sum_le_sum fun i hi => (hu i hi).2

end LinearBracket
end Kawasaki
