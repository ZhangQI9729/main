import Kawasaki.SpectralAnnuli

/-! Geometric summation of annuli. The constants do not involve the grid size. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Chaos
variable {N m : ℕ} {u v w f : Grid N → ℝ} {η L B J : ℝ}
variable {p R : ℝ}

def shellPrice (B p : ℝ) := 49 * B ^ p / (1-(2:ℝ)^(2-2*p))

theorem dyadic_small (hp : 1 < p) : (2:ℝ)^(2-2*p) < 1 :=
  rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem shellPrice_pos (hb : 0 < B) (hp : 1 < p) : 0 < shellPrice B p :=
  div_pos (by positivity) (sub_pos.mpr (dyadic_small hp))

theorem annuli_sum (hw : ∀ k, 0 ≤ w k) (he : ∀ k, w k ≤ B/(1+freqLen (centered k))^2)
    (hb : 0 < B) (hR : 1 ≤ R) (hp : 1 < p) :
    ∑ k, farPart w R k ^ p ≤ shellPrice B p * R^(2-2*p) := by
  have hr := zero_lt_one.trans_le hR
  have hd : ∃ n : ℕ, 1+2*(N:ℝ) < (n+1:ℝ)*R :=
    ⟨2*N+1,by push_cast; nlinarith [show 0 ≤ (N:ℝ)*(R-1) from
      mul_nonneg (by positivity) (sub_nonneg.mpr hR)]⟩
  obtain ⟨n,hn⟩ := hd
  induction n generalizing R with
  | zero =>
    simp only [Nat.cast_zero,zero_add,_root_.one_mul] at hn
    have hz (k : Grid N) : farPart w R k = 0 := by
      exact if_neg (not_le.mpr (lt_of_le_of_lt
        (add_le_add_right (freqLen_box (centered_mem k)) 1) hn))
    simp only [hz,Real.zero_rpow (zero_lt_one.trans hp).ne',sum_const_zero]
    exact mul_nonneg (shellPrice_pos hb hp).le (by positivity)
  | succ n ih =>
    push_cast at hn
    have hn' : 1+2*(N:ℝ) < (n+1:ℝ)*(2*R) := by
      nlinarith [show 0 ≤ (n:ℝ)*R by positivity]
    have hi := ih (by linarith : 1 ≤ 2*R) (by positivity) hn'
    refine (annuli_one hw he hb.le hR hp).trans ((add_le_add_right hi _).trans_eq ?_)
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
    have hq : 0 < 1-(2:ℝ)^(2-2*p) := sub_pos.mpr (dyadic_small hp)
    have ha : shellPrice B p * (1-(2:ℝ)^(2-2*p)) = 49*B^p :=
      div_mul_cancel₀ _ hq.ne'
    linarith only [congrArg (fun z : ℝ => z * R^(2-2*p)) ha]

end Kawasaki.Chaos

