import Kawasaki.CylinderApprox

/-! Rotate the complement of a finite set by a right angle and the
finite part by a small positive angle. The cost can be made arbitrarily
small, uniformly over the set of observed coordinates. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {J Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u r : J → ℝ} {X : Ω → J → ℝ} {g : J → Ω → ℝ} {A : Finset J}

theorem small_angles {b : J → ℝ} (hb : Summable b) (hn : ∀ i, 0 ≤ b i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Finset J) (r : J → ℝ), (∀ i, sin (r i) ≠ 0) ∧ (∀ i ∉ A, r i = π/2) ∧
      ∀ S : Finset J, ∑ i ∈ S, r i^2 * b i ≤ ε^2 := by
  classical
  have hu := hb.mul_left ((π/2)^2)
  obtain ⟨A,hA⟩ := summable_iff_vanishing.mp hu (Iio (ε^2/2)) (gt_mem_nhds (by positivity))
  have ht : Tendsto (fun x : ℝ => x^2 * ∑' i, b i) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id.mono_right nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).pow 2).mul_const (∑' i, b i))
  have hL : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have hR : ∀ᶠ x in 𝓝[>] (0:ℝ), x < π := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pi_pos)
  obtain ⟨δ,hδ,hπ,h₀⟩ := (hL.and (hR.and
    (ht.eventually (gt_mem_nhds (by positivity : 0 < ε^2/2))))).exists
  let r (i : J) := if i ∈ A then δ else π/2
  refine ⟨A,r,fun i => ?_,fun i hi => if_neg hi,fun S => ?_⟩
  · by_cases hi : i ∈ A
    · rw [show r i = δ from if_pos hi]
      exact (sin_pos_of_pos_of_lt_pi hδ hπ).ne'
    simp [r,hi]
  have he : (∑ i ∈ S ∩ A, r i^2*b i) ≤ ε^2/2 := by
    apply le_trans _ (le_of_lt h₀)
    rw [show ∑ i ∈ S ∩ A, r i^2*b i = ∑ i ∈ S ∩ A, δ^2*b i from
      Finset.sum_congr rfl fun i hi => by rw [show r i = δ from if_pos (Finset.mem_inter.mp hi).2],
      ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hb.sum_le_tsum _ (fun i _ => hn i)) (sq_nonneg _)
  have he' : (∑ i ∈ S \ A, r i^2*b i) ≤ ε^2/2 := by
    rw [show ∑ i ∈ S \ A, r i^2*b i = ∑ i ∈ S \ A, (π/2)^2*b i from
      Finset.sum_congr rfl fun i hi => by
        rw [show r i = π/2 from if_neg (Finset.mem_sdiff.mp hi).2]]
    exact le_of_lt (hA _ Finset.sdiff_disjoint)
  rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := A)),
    show S \ (S ∩ A) = S \ A by ext; simp]
  linarith

end Kawasaki.Reversal
