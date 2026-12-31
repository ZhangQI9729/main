import Kawasaki.GridBlocks

/-! §2, e:blockmoment, including the point mass in the last block.
The choice θ=0 yields the absolute mass bound. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {θ : ℝ} {ρ : Plane → ℝ}

theorem evalMoment_sub (N : ℕ) (a b : Frequency → ℝ) (θ : ℝ) (v : Torus) :
    evalMoment N (a-b) θ v ≤ evalMoment N a θ v + evalMoment N b θ v := by
  unfold evalMoment
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [evalKernel_sub, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)

theorem stencilMoment_sub (N : ℕ) (a b : Frequency → ℝ) (θ : ℝ) :
    stencilMoment N (a-b) θ ≤ stencilMoment N a θ + stencilMoment N b θ := by
  simpa only [evalMoment_grid] using evalMoment_sub N a b θ (gridPoint (0 : Grid N))

theorem stencilMoment_one (N : ℕ) (θ : ℝ) :
    stencilMoment N (fun _ => 1) θ = (0:ℝ)^θ := by
  simp [stencilMoment,stencil_one,apply_ite norm,ite_mul]

theorem weight_succ (θ : ℝ) (j : ℕ) :
    dyadicWeight θ (j+1) = dyadicWeight θ j * (2:ℝ)^θ := pow_succ _ _

theorem weight_rpow (θ : ℝ) (j : ℕ) :
    dyadicWeight θ j = ((2:ℝ)^j)^θ := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (j:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),dyadicWeight]

theorem Cutoff.block_moment (h : Cutoff ρ) (hθ : 0 ≤ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
      (∀ j ≤ gridTop N, ∀ v, dyadicWeight θ j * evalMoment N (gridBand ρ N j) θ v ≤ C) ∧
      (∀ j ∈ gridLevels N, dyadicWeight θ j * stencilMoment N (gridBand ρ N j) θ ≤ C) := by
  obtain ⟨A,hA,ha⟩ := h.evalMoment_cut hθ
  have ht : 0 < (2:ℝ)^θ := by positivity
  refine ⟨1+A+(2:ℝ)^θ*A,by positivity,fun N hN => ?_⟩
  have hb (j : ℕ) (hj : j ≤ gridTop N) (v : Torus) :
      dyadicWeight θ j * evalMoment N (cutSymbol ρ (2^j)) θ v ≤ A := by
    rw [weight_rpow, mul_comm,← le_div_iff₀ (by positivity)]
    exact ha _ (one_le_pow₀ (by norm_num)) N (gridTop_cut hN hj) v
  have hg (j : ℕ) (hj : j ≤ gridTop N) (v : Torus) :
      dyadicWeight θ j * evalMoment N (gridBand ρ N j) θ v ≤ 1+A+2^θ*A := by
    rw [gridBand,if_pos hj]
    cases j with
    | zero =>
      have hh := hb 0 hj v
      rw [band]
      rw [pow_zero] at hh
      linarith [mul_pos ht hA]
    | succ j =>
      change _ * evalMoment N (cutSymbol ρ (2^(j+1)) - cutSymbol ρ (2^j)) θ v ≤ _
      apply (mul_le_mul_of_nonneg_left (evalMoment_sub _ _ _ _ _) (weight_pos _ _).le).trans
      rw [mul_add]
      apply le_trans (add_le_add (hb _ hj _) (d := 2^θ*A) ?_) (by linarith)
      rw [weight_succ, mul_comm (dyadicWeight _ _),mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb j (by omega) _) ht.le
  refine ⟨hg, fun j hj => ?_⟩
  rcases gridLevel_cases hj with hlow|rfl
  · simpa only [evalMoment_grid] using hg j hlow (gridPoint (0 : Grid N))
  rw [gridBand_last]
  apply (mul_le_mul_of_nonneg_left (stencilMoment_sub _ _ _ _) (weight_pos _ _).le).trans
  rw [mul_add,stencilMoment_one]
  have hd : dyadicWeight θ (gridTop N+1) * (0:ℝ)^θ ≤ 1 := by
    rcases hθ.eq_or_lt with hx|hx
    · subst θ; simp [dyadicWeight]
    rw [Real.zero_rpow hx.ne',mul_zero]; norm_num
  have hs := hb (gridTop N) le_rfl (gridPoint (0 : Grid N))
  rw [evalMoment_grid] at hs
  apply le_trans (add_le_add hd (d := 2^θ*A) ?_) (by linarith)
  rw [weight_succ, mul_comm (dyadicWeight _ _),mul_assoc]
  exact mul_le_mul_of_nonneg_left hs ht.le

end Kawasaki
