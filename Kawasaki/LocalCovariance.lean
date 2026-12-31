import Kawasaki.GaussFilter

/-! Logarithmic covariance mass at the active cutoff, even on a
much finer grid. The first cutoff leaves only the absent zero mode. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}
variable {B D r : ℝ}
variable {ρ : Plane → ℝ} {ψ φ : Frequency → ℝ} {J L n l : ℕ} {q : ℕ} {v₀ : Torus} {z₀ : ℂ}

def stage (ρ : Plane → ℝ) (J : ℕ) (k : Frequency) :=
  if J ≤ 1 then (if k = 0 then (1:ℝ) else 0) else cutSymbol ρ J k

theorem stage_pass (H : Cutoff ρ) (J : ℕ) : Pass (stage ρ J) 0 := by
  by_cases hj : J ≤ 1
  · refine ⟨fun k => by simp [stage,hj],fun k => ?_,fun k => ?_,fun k hk => ?_⟩
    · simp only [stage,if_pos hj]; split <;> norm_num
    · simp only [stage,if_pos hj]; split <;> norm_num
    · have hz : k = 0 := by
        by_contra h
        simp only [Nat.cast_zero] at hk
        exact (freqLen_pos h).not_ge hk
      simp [stage,hj,hz]
  have he : stage ρ J = cutSymbol ρ J := by funext; simp [stage,hj]
  rw [he]; exact (cut_pass H (by omega : 0 < J)).mono (Nat.zero_le _)

theorem stage_lower (H : Cutoff ρ) (hi : 2^n ≤ J) {k : Frequency}
    (hk : freqLen k < (2^n:ℕ)) : stage ρ J k = 1 := by
  have hh : freqLen k < J := hk.trans_le (by exact_mod_cast hi)
  unfold stage
  split
  · next hj =>
    have h₁ : (J:ℝ) ≤ 1 := by exact_mod_cast hj
    exact if_pos (by by_contra hn; exact (unit_frequency hn).not_gt (hh.trans_le h₁))
  · exact H.one (by exact_mod_cast (by omega : 0 < J)) hh.le

theorem stage_upper (H : Cutoff ρ) (hi : J ≤ 2^(n+1)) {k : Frequency}
    (hk : k ∉ freqBox (sizeAt n)) : stage ρ J k = 0 := by
  have hk' : k ≠ 0 := by intro he; simp [he,InBox] at hk
  have h₁ : (sizeAt n:ℝ) < freqLen k :=
    lt_of_not_ge fun h => hk (mem_freqBox.mpr (inBox_of_freqLen h))
  unfold stage
  split
  · rfl
  · apply H.zero (by exact_mod_cast (by omega : 0 < J))
    apply le_trans _ h₁.le
    exact_mod_cast (by rw [pow_succ] at hi; unfold sizeAt; omega : 2*J ≤ sizeAt n)

variable {U : Frequency → ℝ} (h : Covariance U N B)
include h

theorem stage_mass (H : Cutoff ρ) (hi : J ≤ 2^(n+1)) (L : ℕ) :
    ∑ k, Chaos.spectrum N U (stage ρ J) (stage ρ L) k ≤ Chaos.massCost B (sizeAt n) := by
  have he (k : Frequency) (hk : k ∈ freqBox N) :
      stage ρ J k * stage ρ L k * U k ≤
        if k ∈ freqBox (sizeAt n) then B*(freqLen k^2)⁻¹ else 0 := by
    split
    · apply le_trans _ (h.decay k hk)
      exact mul_le_of_le_one_left (h.nonneg k hk)
        (mul_le_one₀ ((stage_pass H J).le_one _) ((stage_pass H L).nonneg _)
          ((stage_pass H L).le_one _))
    · next h₀ => simp [stage_upper H hi h₀]
  unfold Chaos.spectrum
  rw [sum_centered N (fun k => stage ρ J k*stage ρ L k*U k)]
  apply (sum_le_sum he).trans
  rw [← sum_filter]
  apply (sum_le_sum_of_subset_of_nonneg (t := freqBox (sizeAt n)) (f := fun k => B*(freqLen k^2)⁻¹)
    (fun _ hk => (mem_filter.mp hk).2) (fun _ _ _ => mul_nonneg h.pos.le (by positivity))).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (green_sum _) h.pos.le).trans
    (le_add_of_nonneg_left zero_le_one)

theorem stage_change (H : Cutoff ρ) (hi : 2^n ≤ J) (hl : 2^n ≤ L) (k : Grid N) :
    |Chaos.spectrum N U (stage ρ J) (stage ρ J) k -
      Chaos.spectrum N U (stage ρ J) (stage ρ L) k| ≤ changeCost B (2^n) := by
  rcases lt_or_ge (freqLen (centered k)) (2^n:ℕ) with hk|hk
  · rw [Chaos.spectrum,Chaos.spectrum,stage_lower H hi hk,stage_lower H hl hk,sub_self,abs_zero]
    exact change_nonneg h.pos _
  obtain ⟨ha,ha'⟩ := h.bound (stage_pass H J) (stage_pass H J) k
  obtain ⟨hb,hb'⟩ := h.bound (stage_pass H J) (stage_pass H L) k
  apply le_trans (b := U (centered k)) (abs_le.mpr ⟨by linarith,by linarith⟩)
  apply (h.decay _ (mem_freqBox.mpr (centered_mem k))).trans
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (pow_pos (lt_of_lt_of_le (by positivity) hk) 2) (by positivity)).mpr
      (pow_le_pow_left₀ (by positivity) hk 2)) h.pos.le

end Kawasaki.Auxiliary
