import Kawasaki.TimeGridPrice

/-! From two fixed-time moment bounds to a supremum-in-time estimate on any compact interval. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.TimeGrid
variable {T : ℝ} {K j n i p : ℕ} {E : Type} [NormedAddCommGroup E]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → C(Window T,E)}
    {hT : 0 < T} {A B : ℝ}

theorem initial_bound (hT : 0 < T) (hK : 0 < K) (hA : 0 ≤ A)
    (hu : ∀ t, Integrable (fun w => ‖F w t‖^p) P ∧ (∫ w, ‖F w t‖^p ∂P) ≤ A) :
    Integrable (fun w => initial hT K p (F w)) P ∧
      (∫ w, initial hT K p (F w) ∂P) ≤ 2*K*A := by
  unfold initial
  have hi (i) (_ : i ∈ range (K+1)) := (hu (atIndex hT K i)).1
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  apply (sum_le_sum fun i _ => (hu (atIndex hT K i)).2).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K+1 ≤ 2*K)) hA

theorem changes_bound (hT : 0 < T) (hK : 0 < K) (hp : 3 ≤ p) (hB : 0 ≤ B)
    (hu : ∀ s t : Window T, s.val ≤ t.val →
      Integrable (fun w => ‖F w t - F w s‖^(2*p)) P ∧
      (∫ w, ‖F w t - F w s‖^(2*p) ∂P) ≤ B*(t.val-s.val)^p) (j : ℕ) :
    Integrable (fun w => change hT K (2*p) j (F w)) P ∧
      (∫ w, change hT K (2*p) j (F w) ∂P) ≤ 32*K*B*(T/K)^p*((2:ℝ)⁻¹)^j := by
  let S := range (count K (j+1)+1)
  let u i := atIndex hT (count K j) (i/16)
  let v i := atIndex hT (count K (j+1)) i
  have he (i) (hi : i ∈ S) : (u i).val ≤ (v i).val ∧ (v i).val - (u i).val ≤ T/count K j := by
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold u v
    rw [succ] at hi' ⊢
    exact step hT (count_pos hK _) hi'
  have hi (i) (hi' : i ∈ S) := (hu (u i) (v i) (he i hi').1).1.const_mul (((2:ℝ)^j)^(2*p))
  simp only [change,mul_pow]
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  refine le_trans ?_ (refinement_price hK hp hT hB j)
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,← card_range (count K (j+1)+1),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi' => ?_
  rw [integral_const_mul]
  have he' := he i hi'
  exact mul_le_mul_of_nonneg_left ((hu _ _ he'.1).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr he'.1) he'.2 _) hB))
      (by positivity)

theorem sup_moment (hT : 0 < T) (hK : 0 < K) (hp : 3 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hm : AEStronglyMeasurable F P)
    (hu : ∀ t, Integrable (fun w => ‖F w t‖^(2*p)) P ∧ (∫ w, ‖F w t‖^(2*p) ∂P) ≤ A)
    (hv : ∀ s t : Window T, s.val ≤ t.val →
      Integrable (fun w => ‖F w t - F w s‖^(2*p)) P ∧
      (∫ w, ‖F w t - F w s‖^(2*p) ∂P) ≤ B*(t.val-s.val)^p) :
    Integrable (fun w => ‖F w‖^(2*p)) P ∧ (∫ w, ‖F w‖^(2*p) ∂P) ≤
      3^(2*p)*(2*K*A+(32*K*B*(T/K)^p)*2) := by
  obtain ⟨hi,hi'⟩ := initial_bound hT hK hA hu
  exact moment_grid hK (by omega) hm hi hi' (changes_bound hT hK hp hB hv)

end Kawasaki.TimeGrid

