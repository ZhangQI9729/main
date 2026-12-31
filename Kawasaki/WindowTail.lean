import Kawasaki.DyadicCauchy

/-! A numerical bound uniform over all laws satisfying the same
dyadic window estimate. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω E : Type} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E]
    {G : Bool → ℕ → Ω → E} {p l : ℕ} {C : ℝ}

def windowTail (C : ℝ) (p l : ℕ) :=
  (2*((∑' n, portion C p n) - ∑ n ∈ range l, portion C p n))^p

theorem windowTail_nonneg (hC : 0 ≤ C) (hp : 0 < p) (l : ℕ) : 0 ≤ windowTail C p l := by
  have h := (portion_summable C hp).sum_le_tsum (range l)
    (fun n _ => portion_nonneg hC p n)
  exact pow_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) _

theorem windowTail_limit (C : ℝ) (hp : 0 < p) : Tendsto (windowTail C p) atTop (𝓝 0) := by
  have h := (portion_summable C hp).hasSum.tendsto_sum_nat
  simpa only [windowTail,sub_self,mul_zero,zero_pow hp.ne'] using
    (((h.const_sub (∑' n, portion C p n)).const_mul 2).pow p)

theorem WindowEstimate.uniform (h : WindowEstimate P G p C) {i j : ℕ} (hi : 2^l ≤ i)
    (hj : 2^l ≤ j) :
    (∫ x, ‖G false i x-G false j x‖^p ∂P) ≤ windowTail C p l := by
  have he (k : ℕ) (hk : 2^l ≤ k) :
      lpNorm (G false k-G false (2^l)) p P ≤
        (∑' n, portion C p n) - ∑ n ∈ range l, portion C p n := by
    apply (h.anchor l false k hk).trans
    have hn := Nat.le_log_of_pow_le (by decide : 1 < 2) hk
    rw [sum_Ico_eq_sub _ (hn.trans (Nat.le_succ _))]
    exact sub_le_sub ((portion_summable C h.pos).sum_le_tsum _
      (fun n _ => portion_nonneg h.constant p n)) le_rfl
  have hx : AllLp P (G false i-G false j) := (h.finite _ _).sub (h.finite _ _)
  erw [← hx.power_norm h.pos]
  unfold windowTail
  apply pow_le_pow_left₀ lpNorm_nonneg _ p
  rw [two_mul,← sub_sub_sub_cancel_right (G false i) (G false j) (G false (2^l))]
  have hf : MemLp (G false i - G false (2^l)) p P :=
    (h.finite _ _ _ (by finiteness)).sub (h.finite _ _ _ (by finiteness))
  exact (lpNorm_sub_le hf (by exact_mod_cast h.pos)).trans (add_le_add (he i hi) (he j hj))

end Kawasaki
