import Kawasaki.PowerNorm
import Kawasaki.MomentCauchy

/-! From estimates in a dyadic annulus to Cauchy convergence for
arbitrary radii, including comparisons of different cutoff types. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω E : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] {F : Ω → E} {p n : ℕ} {r C : ℝ}

variable {G : Bool → ℕ → Ω → E}

def JointCauchy (P : Measure Ω) (G : Bool → ℕ → Ω → E) :=
  ∀ q : ℝ, 1 ≤ q → ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∀ b b',
    (∫ x, ‖G b i x - G b' j x‖ ^ q ∂P) ≤ ε

structure WindowEstimate (P : Measure Ω) (G : Bool → ℕ → Ω → E) (p : ℕ) (C : ℝ) : Prop where
  finite : ∀ b i, AllLp P (G b i)
  pos : 0 < p
  constant : 0 ≤ C
  step : ∀ (n : ℕ) b i, 2^n ≤ i → i ≤ 2^(n+1) →
    (∫ x, ‖G b i x - G false (2^n) x‖^p ∂P) ≤ C*((n:ℝ)+1)^(2*p)*((4:ℝ)⁻¹)^n

namespace WindowEstimate
variable (h : WindowEstimate P G p C)
include h

omit [IsProbabilityMeasure P] in
theorem norm_step (n : ℕ) (b : Bool) (i : ℕ) (hi : 2^n ≤ i) (hj : i ≤ 2^(n+1)) :
    lpNorm (G b i - G false (2^n)) p P ≤ portion C p n := by
  apply le_of_pow_le_pow_left₀ h.pos.ne' (portion_nonneg h.constant _ _)
  have hl : AllLp P (G b i - G false (2^n)) := (h.finite _ _).sub (h.finite _ _)
  rw [hl.power_norm h.pos,portion_pow h.constant h.pos]
  exact h.step n b i hi hj

omit [IsProbabilityMeasure P] in
theorem anchor (l : ℕ) (b : Bool) (i : ℕ) (hi : 2^l ≤ i) :
    lpNorm (G b i - G false (2^l)) p P ≤
      ∑ n ∈ Finset.Ico l (Nat.log 2 i+1), portion C p n := by
  let k := Nat.log 2 i
  have hk : l ≤ k := Nat.le_log_of_pow_le (by decide) hi
  have hn : i ≠ 0 := (lt_of_lt_of_le (by positivity) hi).ne'
  have hp : 1 ≤ (p:ℝ≥0∞) := by exact_mod_cast h.pos
  have ht := h.norm_step k b i (Nat.pow_log_le_self _ hn) (Nat.lt_pow_succ_log_self
    (by decide : 1 < 2) i).le
  let a := fun m : ℕ => G false (2^m)
  have hl : lpNorm (a k - a l) p P ≤ ∑ n ∈ Finset.Ico l k, portion C p n := by
    rw [← Finset.sum_Ico_sub a hk]
    have hm (i : ℕ) (_ : i ∈ Finset.Ico l k) : MemLp (a (i+1)-a i) p P :=
      (h.finite _ _ _ (by finiteness)).sub (h.finite _ _ _ (by finiteness))
    exact (lpNorm_sum_le hm hp).trans (Finset.sum_le_sum fun n _ =>
      h.norm_step n _ _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)) le_rfl)
  rw [Finset.sum_Ico_succ_top hk,add_comm,← sub_add_sub_cancel (G b i) (a k) (G false (2^l))]
  exact (lpNorm_add_le ((h.finite _ _ _ (by finiteness)).sub
    (h.finite _ _ _ (by finiteness))) hp).trans (add_le_add ht hl)

theorem cauchy (hq : 0 < r) (hp : r ≤ p) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∀ b b', (∫ x, ‖G b i x - G b' j x‖^r ∂P) ≤ ε := by
  let δ := ε^r⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  have hc := (portion_summable C h.pos).hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨l,hl⟩ := Metric.cauchySeq_iff'.mp hc (δ/2) (half_pos hd)
  have ha (i : ℕ) (hi : 2^l ≤ i) (b : Bool) : lpNorm (G b i-G false (2^l)) p P ≤ δ/2 := by
    refine (h.anchor l b i hi).trans ?_
    have hk := Nat.le_log_of_pow_le (by decide : 1 < 2) hi
    have hh := hl _ (hk.trans (Nat.le_succ _))
    rw [Real.dist_eq] at hh
    rw [Finset.sum_Ico_eq_sub _ (hk.trans (Nat.le_succ _))]
    exact (le_abs_self _).trans hh.le
  refine ⟨2^l,fun i hi j hj b b' => ?_⟩
  have hh : lpNorm (G b i - G b' j) p P ≤ δ := by
    rw [← sub_sub_sub_cancel_right (G b i) (G b' j) (G false (2^l))]
    have hf : MemLp (G b i - G false (2^l)) p P :=
      (h.finite _ _ _ (by finiteness)).sub (h.finite _ _ _ (by finiteness))
    exact (lpNorm_sub_le hf (by exact_mod_cast h.pos)).trans
      ((add_le_add (ha i hi b) (ha j hj b')).trans_eq (add_halves _))
  have hu : AllLp P (G b i - G b' j) := (h.finite _ _).sub (h.finite _ _)
  exact (hu.lower_exponent hq hp hh).trans_eq (Real.rpow_inv_rpow hε.le hq.ne')

end WindowEstimate
end Kawasaki
