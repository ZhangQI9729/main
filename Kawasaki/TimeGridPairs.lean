import Kawasaki.TimeGridIncrements

/-! Moment control for arrays of nearby times, before choosing any continuous modification. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.TimeGrid
variable {T : ℝ} {K j n i p : ℕ} {E : Type} [NormedAddCommGroup E]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Window T → Ω → E}
  {hT : 0 < T} {A B : ℝ}

structure Control (P : Measure Ω) (X : Window T → Ω → E) (p : ℕ) (B : ℝ) : Prop where
  large : 3 ≤ p
  positive : 0 ≤ B
  estimate : ∀ s t : Window T, s.val ≤ t.val →
    Integrable (fun w => ‖X t w-X s w‖^(2*p)) P ∧
      (∫ w, ‖X t w-X s w‖^(2*p) ∂P) ≤ B*(t.val-s.val)^p

theorem Control.pairs (h : Control P X p B) (hT : 0 < T)
    (N : ℕ → ℕ) (hl : ∀ j, N j ≤ count 1 (j+1)+1) (u v : ℕ → ℕ → Window T)
    (he : ∀ j i, i < N j → (u j i).val ≤ (v j i).val ∧
      (v j i).val-(u j i).val ≤ T/count 1 j) :
    ∀ᵐ w ∂P, ∃ C ≥ (0:ℝ), ∀ j i, i < N j →
      dist (X (u j i) w) (X (v j i) w) ≤ C*((2:ℝ)⁻¹)^j := by
  let g j i w := ((2:ℝ)^j * ‖X (v j i) w-X (u j i) w‖)^(2*p)
  let f j w := ∑ i ∈ range (N j), g j i w
  have hg (j i) (hi : i ∈ range (N j)) : Integrable (g j i) P := by
    simp only [g,mul_pow]
    exact (h.estimate _ _ (he j i (mem_range.mp hi)).1).1.const_mul _
  have hi (j) : Integrable (f j) P := integrable_finset_sum _ (hg j)
  have hn (j w) : 0 ≤ f j w := sum_nonneg fun _ _ => by unfold g; positivity
  have hb (j) : (∫ w, f j w ∂P) ≤ 32*(1:ℕ)*B*(T/(1:ℕ))^p*((2:ℝ)⁻¹)^j := by
    have hB := h.positive
    unfold f
    rw [integral_finset_sum _ (hg j)]
    refine le_trans ?_ (refinement_price Nat.one_pos h.large hT hB j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show (N j:ℝ) ≤ count 1 (j+1)+(1:ℝ) by exact_mod_cast hl j) (by positivity))
    rw [← card_range (N j),← nsmul_eq_mul,← sum_const,card_range]
    apply sum_le_sum
    intro i hi'
    have h' := he j i (mem_range.mp hi')
    simp only [g,mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((h.estimate _ _ h'.1).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr h'.1) h'.2 _) hB))
        (by positivity)
  filter_upwards [(positive_series hi hn hb).1] with w hw
  let S := ∑' j, f j w
  have hS : 0 ≤ S := tsum_nonneg fun j => hn j w
  let C := S ^ (((2*p:ℕ):ℝ)⁻¹)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,fun j i hij => ?_⟩
  have hp : 2*p ≠ 0 := by have := h.large; omega
  have hh : g j i w ≤ C^(2*p) := by
    rw [show C^(2*p) = S from Real.rpow_inv_natCast_pow hS hp]
    exact (single_le_sum (f := fun k => g j k w) (fun _ _ => by unfold g; positivity)
      (mem_range.mpr hij)).trans (hw.le_tsum j (fun k _ => hn k w))
  rw [dist_comm,dist_eq_norm,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact le_of_pow_le_pow_left₀ hp hC hh

end Kawasaki.TimeGrid

