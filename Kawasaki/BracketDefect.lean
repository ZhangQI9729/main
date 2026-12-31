import Kawasaki.RateDefect

/-! The rank one term is paired against the smoothed spin field,
so it carries two powers of the fluctuation amplitude. -/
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
variable {w : State N}

def rowWeight (K : Kac (Grid N)) (u : Grid N → ℝ) := energy (K.apply u) + mass u ^ 2

theorem weight_energy (K : Kac (Grid N)) (u : Grid N → ℝ) :
    energy (K.apply u) ≤ rowWeight K u := le_add_of_nonneg_right (sq_nonneg _)

theorem weight_nonneg (K : Kac (Grid N)) (u : Grid N → ℝ) :
    0 ≤ rowWeight K u := (energy_nonneg _).trans (weight_energy K u)

theorem weight_pos (K : Kac (Grid N)) (hu : u ≠ 0) : 0 < rowWeight K u := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hu
  have hm : 0 < mass u := sum_pos' (fun _ _ => abs_nonneg _) ⟨x,mem_univ _,abs_pos.mpr hx⟩
  exact add_pos_of_nonneg_of_pos (energy_nonneg _) (sq_pos_of_pos hm)

def bracketCost (B : ℝ) := 2*(4*deviationCost B+B)+2

theorem bracketCost_pos (hB : 0 < B) : 0 < bracketCost B := by
  have := deviationCost_pos hB; unfold bracketCost; positivity

theorem spin_loading (K : Kac (Grid N)) (δ : ℝ) (σ : Config (Grid N)) (u : Grid N → ℝ) :
    ∑ x, spin σ x*loading K δ u x = evaluate u (K.rescaled δ σ) := by
  simp only [loading,evaluate,Kac.rescaled,Kac.field,← mul_div_assoc,← sum_div,K.apply_symm (spin σ)]

theorem Scale.bracket_defect (a : Scale K β θ Q δ m c B) (hm : mag w.1 = m)
    (hu : ∑ x, u x = 0) :
    |K.auxBracket β Q w.1 (loading K δ u)-2*energy (K.apply u)| ≤
      bracketCost B*δ*rowWeight K u*rough K δ w^2 := by
  have hd := a.hd
  have hB := a.hB
  have hn : (0:ℝ) < Fintype.card (Grid N) := by positivity
  have h0 : ∑ x, loading K δ u x = 0 := by
    rw [show ∑ x, loading K δ u x = (∑ x, K.apply u x)/δ by simp [loading,sum_div],
      apply_total,hu,zero_div]
  have he := K.auxBracket_error β w.1 a.temp (a.spin hm)
    (by positivity : 0 ≤ (B+1)*δ^2) a.kernel a.hQ.le _ h0
  rw [mul_assoc,energy_loading K hd a.hq,mul_right_comm (2*Q),mul_assoc 2 Q,
    energy_loading K hd a.hq,spin_loading,
    show 2*Q/Fintype.card (Grid N) = 2*δ^2 by rw [a.hq]; field_simp] at he
  have hr := rough_one K δ w
  have hr' := zero_lt_one.trans_le hr
  have hs : 4*K.rateDeviation w.1 ((B+1)*δ^2)+|spinMean w.1| ≤
      (4*deviationCost B+B)*(δ*rough K δ w^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hr (by decide : (2:ℕ) ≠ 0)) hd.le) (by
        have := deviationCost_pos hB; positivity))
    linarith [a.rate_defect hm,(a.mean hm).trans
      (le_mul_of_one_le_right (mul_pos hB hd).le hr)]
  have hx := pow_le_pow_left₀ (abs_nonneg _) ((mass_eval u (K.rescaled δ w.1)).trans
    (mul_le_mul_of_nonneg_left (rough_X K δ w) (mass_pos u))) 2
  rw [sq_abs,mul_pow] at hx
  have hq : δ^2 ≤ δ := by rw [sq]; exact mul_le_of_le_one_right hd.le a.unit
  apply he.trans
  have hi := energy_nonneg (K.apply u)
  have hj := mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hi)
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2))
    hx (sq_nonneg _) (by positivity)
  have hk : 0 ≤ 2*(4*deviationCost B+B)*δ*Auxiliary.mass u^2*rough K δ w^2 := by
    have := deviationCost_pos hB; positivity
  unfold bracketCost rowWeight
  linarith [show 0 ≤ 2*δ*energy (K.apply u)*rough K δ w^2 by positivity]

end Kawasaki.Auxiliary
