import Kawasaki.SecondShift

/-! §5, e:convp. Each factor of I-K gains two differences of the annular
profile. The estimate is in counting-measure ℓ¹, uniformly in the volume. -/
open Finset Filter Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
namespace Kac
variable {N : ℕ} {B γ R : ℝ} {K : Kac (Grid N)} {p : Grid N → ℝ}

theorem defect_L1 (ht : K.TranslationInvariant) (hγ : 0 < γ) (hs : K.Supported γ R)
    (hB : 0 ≤ B) (h : ∀ i j, shiftCost (delta (axes N i) p) (axes N j) ≤ B) :
    ∑ x, |K.defect p x| ≤ (2*|R|/γ)^2*B := by
  let Y := (2*|R|/γ)^2*B
  have hx (x : Grid N) : 2 * |K.defect p x| ≤
      ∑ z, K.K 0 z * |delta z (delta z p) (x-z)| := by
    rw [show 2 * |K.defect p x| = |-2*K.defect p x| by
      rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)], defect_central ht]
    apply (abs_sum_le_sum_abs _ _).trans
    simp only [abs_mul, abs_of_nonneg (K.nonneg _ _), le_refl]
  have hh : 2 * ∑ x, |K.defect p x| ≤ Y := by
    rw [mul_sum]
    apply (sum_le_sum fun x _ => hx x).trans
    rw [sum_comm]
    calc
      _ ≤ ∑ z, K.K 0 z * Y := by
        refine sum_le_sum fun z _ => ?_
        have he := Equiv.sum_comp (Equiv.subRight z) (fun x => |delta z (delta z p) x|)
        simp only [Equiv.subRight_apply] at he
        rw [← mul_sum, he]
        by_cases hz : K.K 0 z = 0
        · simp [hz]
        exact mul_le_mul_of_nonneg_left (second_shift hγ hs hz hB h) (K.nonneg _ _)
      _ = Y := by rw [← sum_mul, K.mass, one_mul]
  exact le_trans (le_mul_of_one_le_left (sum_nonneg fun _ _ => abs_nonneg _)
    (by norm_num : (1:ℝ) ≤ 2)) hh

theorem mixed_defect (ht : K.TranslationInvariant) (p : Grid N → ℝ) (l : List (Fin 2)) :
    mixed (axes N) (K.defect p) l = K.defect (mixed (axes N) p l) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [mixed, ih, defect_delta ht, mixed]

theorem iterate_defect_L1 (ht : K.TranslationInvariant) (hγ : 0 < γ) (hs : K.Supported γ R)
    (hB : 0 ≤ B) (m : ℕ)
    (h : ∀ l : List (Fin 2), l.length = 2*m → ∑ x, |mixed (axes N) p l x| ≤ B) :
    ∑ x, |(K.defect^[m]) p x| ≤ (2*|R|/γ)^(2*m)*B := by
  induction m generalizing p B with
  | zero => simpa [mixed] using h [] rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Nat.mul_succ, pow_add, mul_assoc]
    refine ih (by positivity) ?_
    intro l hl
    rw [mixed_defect ht]
    refine defect_L1 ht hγ hs hB (fun i j => ?_)
    exact h (j::i::l) (by simp [hl, Nat.mul_succ])

end Kac

theorem AnnularProfile.convp {P F : Plane → ℝ} {g b R : ℝ} (h : AnnularProfile P)
    (hp : ContDiff ℝ ∞ P) (hf : RadialProfile F R)
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    (hn : Tendsto size atTop atTop) (hg : 0 < g) (hb : 1/2 ≤ b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n)))) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ∑ x, |((K n).defect^[m]) (annularSample P b (size n)) x| ≤
        C * annularError g b (mesh (size n)) ^ m := by
  obtain ⟨B,hB,hh⟩ := h.mixed_sum hp hn hb hb' (2*m)
  refine ⟨(2*|R|)^(2*m)*B+1,by positivity,?_⟩
  filter_upwards [hk, hh] with n hkn hl
  have hstep := annulusStep_pos hb (size n)
  refine (Kac.iterate_defect_L1 hkn.invariant (range_positive hg b _) (hkn.supported hf)
    (by positivity) m hl).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (show 0 ≤ annularError g b (mesh (size n)) ^ m by unfold annularError; positivity))
  unfold annulusStep annularError
  rw [← inv_pow, ← pow_mul, div_pow, mul_pow]
  simp only [div_eq_mul_inv, inv_pow, mul_inv_rev]
  exact le_of_eq (by ring)

end Kawasaki
