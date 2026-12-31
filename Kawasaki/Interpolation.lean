import Kawasaki.Forward

/-! §5, l:ann. Interpolation on a finite cyclic direction. We telescope twice
and induct on the order, absorbing the first difference at a longer step.
The constant does not depend on the period or on the step size. -/
open Finset
noncomputable section
namespace Kawasaki
variable {G : Type*} [AddCommGroup G] {f : G → ℝ} {v : G} {A B : ℝ}

def delta (v : G) (f : G → ℝ) (x : G) := f (x+v) - f x

theorem forward_succ (v : G) (f : G → ℝ) (m : ℕ) :
    forward v f (m+1) = forward v (delta v f) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext x
    change forward v f (m+1) (x+v) - forward v f (m+1) x = _
    rw [ih]
    rfl

theorem delta_sum (v : G) (f : G → ℝ) (h : ℕ) (x : G) :
    ∑ j ∈ range h, delta v f (x+j • v) = f (x+h • v) - f x := by
  simpa only [delta, succ_nsmul, ← add_assoc, zero_smul, add_zero] using
    sum_range_sub (fun j => f (x+j • v)) h

theorem nstep_diff (h : ℕ) (hd : ∀ x, |delta v f x| ≤ B) (x : G) :
    |f (x+h • v) - f x| ≤ h*B := by
  rw [← delta_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    (sum_le_sum (s := range h) fun j _ => hd (x+j • v))

theorem zstep_diff (h : ℤ) (hd : ∀ x, |delta v f x| ≤ B) (x : G) :
    |f (x+h • v) - f x| ≤ h.natAbs*B := by
  cases h with
  | ofNat n => simpa using nstep_diff n hd x
  | negSucc n =>
    have ht := nstep_diff (n+1) hd (x + Int.negSucc n • v)
    rw [abs_sub_comm]
    have he : Int.negSucc n • v = -((n+1) • v) := by
      change (-((↑(n+1:ℕ)):ℤ)) • v = _
      rw [neg_smul, natCast_zsmul]
    rw [he, add_assoc, neg_add_cancel, add_zero] at ht
    rw [he]
    exact ht

theorem interpolate_two (h : ℕ) (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ A)
    (hd : ∀ x, |delta v (delta v f) x| ≤ B) (x : G) :
    h*|delta v f x| ≤ 2*A + (h:ℝ)^2*B := by
  have he : h*delta v f x = (f (x+h • v)-f x) +
      ∑ j ∈ range h, (delta v f x - delta v f (x+j • v)) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, delta_sum]; ring
  have hb : ∑ j ∈ range h, |delta v f x-delta v f (x+j • v)| ≤ h*(h*B) := by
    apply le_trans (sum_le_sum (fun j hj => show |delta v f x-delta v f (x+j • v)| ≤ h*B by
      rw [abs_sub_comm]
      exact (nstep_diff j hd x).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (mem_range.mp hj).le) hB)))
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [show (h:ℝ)*|delta v f x| = |h*delta v f x| by rw [abs_mul, Nat.abs_cast],
    he, sq, mul_assoc]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans hb)
  exact (abs_sub _ _).trans ((add_le_add (hf _) (hf _)).trans_eq (two_mul _).symm)

theorem discrete_interpolation (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {H : Type*} [AddCommGroup H] [Fintype H] (v : H) (f : H → ℝ) (h : ℕ) (A B : ℝ), 0 < h → 0 ≤ A → 0 ≤ B →
      (∀ x, |f x| ≤ A) → (∀ x, |forward v f (m+2) x| ≤ B) →
      ∀ x, h * |delta v f x| ≤ C * (A + (h:ℝ)^(m+2) * B) := by
  induction m with
  | zero =>
    refine ⟨2, by norm_num, fun {_} _ _ v f h A B _ _ hB hf hd x => ?_⟩
    have ht := interpolate_two h hB hf (v := v) (fun x => hd x) x
    change _ ≤ 2*(A + (h:ℝ)^2*B)
    linarith [mul_nonneg (sq_nonneg (h:ℝ)) hB]
  | succ m ih =>
    obtain ⟨C,hC,hi⟩ := ih
    obtain ⟨d,hd⟩ := exists_nat_gt (2*C)
    have hd0 : 0 < (d:ℝ) := by linarith
    have dp : 0 < d := by exact_mod_cast hd0
    refine ⟨4 + 2*C*(d:ℝ)^(m+2), by
      have : 0 ≤ 2*C*(d:ℝ)^(m+2) := by
        have h : 0 ≤ C := by linarith
        positivity
      linarith, ?_⟩
    intro H _ _ v f h A B hp hA hB hf hm x
    have hC0 : 0 < C := by linarith
    have h0 : 0 < (h:ℝ) := by positivity
    obtain ⟨y,_,hy⟩ := exists_max_image univ (fun z => |delta v f z|) ⟨x,mem_univ _⟩
    let M := |delta v f y|
    have hM : 0 ≤ M := abs_nonneg _
    have hD := hi v (delta v f) (d*h) M B (Nat.mul_pos dp hp) hM hB
      (fun z => hy z (mem_univ _)) (by
        intro z
        rw [← forward_succ]
        exact hm z)
    let E := C * (M + ((d*h:ℕ):ℝ)^(m+2)*B)
    have hE : 0 ≤ E := by unfold E; positivity
    have hD' : ∀ z, |delta v (delta v f) z| ≤ E/(h*C*2) := by
      intro z
      rw [le_div_iff₀ (by positivity)]
      apply le_trans _ (hD z)
      rw [Nat.cast_mul, mul_comm _ (h*C*2)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hd.le h0.le]
    have ht := interpolate_two h (by positivity) hf hD' y
    change (h:ℝ)*M ≤ 2*A + (h:ℝ)^2 * (E/(h*C*2)) at ht
    rw [show (h:ℝ)^2 * (E/(h*C*2)) =
        (h*M + (d:ℝ)^(m+2)*(h:ℝ)^(m+3)*B)/2 by
      unfold E; rw [Nat.cast_mul, mul_pow, pow_succ _ (m+2)]; field_simp] at ht
    apply (mul_le_mul_of_nonneg_left (hy x (mem_univ _)) h0.le).trans
    change (h:ℝ)*M ≤ (4+2*C*(d:ℝ)^(m+2))*(A + (h:ℝ)^(m+3)*B)
    have hnon : 0 ≤ (h:ℝ)^(m+3)*B := by positivity
    have hdec : 0 ≤ (d:ℝ)^(m+2)*((h:ℝ)^(m+3)*B) := by positivity
    linarith [mul_le_mul_of_nonneg_right hC hdec,
      show 0 ≤ 2*C*(d:ℝ)^(m+2)*A by positivity]

end Kawasaki
