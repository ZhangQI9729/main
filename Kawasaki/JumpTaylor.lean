import Kawasaki.RowTaylor

/-! Sum the cubic remainders with the actual exchange rates. -/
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
variable {w : State N} {x : ℝ}

def powerCorrection (K : Kac (Grid N)) (β Q : ℝ) (v : Grid N → ℝ)
    (σ : Config (Grid N)) (p : ℕ) (x : ℝ) :=
  correction K β Q v σ x (fun z => z^(p+2)) ((p+2:ℝ)*x^(p+1))

theorem correction_error (K : Kac (Grid N)) (β : ℝ) (hQ : 0 ≤ Q) (σ : Config (Grid N))
    (hx : |x| ≤ R) (hr : 1 ≤ R) (hv : ∀ i, |v i| ≤ T) (ht : 4*T ≤ 1) (p : ℕ) :
    |powerCorrection K β Q v σ p x - pairs p*x^p*K.auxBracket β Q σ v| ≤
      tailCost p*R^p*(4*T)*K.auxBracket β Q σ v := by
  rw [powerCorrection,correction,bracket_expansion,mul_left_comm _ Q,mul_left_comm _ Q,
    ← mul_sub,abs_mul,abs_of_nonneg hQ]
  apply mul_le_mul_of_nonneg_left _ hQ
  simp only [mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [mul_left_comm (pairs p*x^p),← mul_sub,abs_mul,
    abs_of_nonneg (K.auxRate_nonneg _ _ _ _),mul_left_comm _ (K.auxRate β σ i j)]
  exact mul_le_mul_of_nonneg_left (jump_tail hx hr (spin_jump_bound σ v hv i j) ht p)
    (K.auxRate_nonneg _ _ _ _)

def jumpTaylorCost (B : ℝ) (p : ℕ) :=
  tailCost p*4*B*mgfCost + pairs p*bracketCost B

theorem jumpTaylorCost_pos (hB : 0 < B) (p : ℕ) : 0 < jumpTaylorCost B p := by
  have := tailCost_nonneg p; have := mgfCost_pos; have := pairs_pos p; have := bracketCost_pos hB
  unfold jumpTaylorCost; positivity

theorem Scale.jump_taylor (a : Scale K β θ Q δ m c B) (hm : mag w.1 = m)
    (hu : u ∈ ball N) (p : ℕ) :
    |powerCorrection K β Q (loading K δ u) w.1 p (project K δ u w) -
      2*pairs p*energy (K.apply u)*project K δ u w^p| ≤
      jumpTaylorCost B p*δ*rowWeight K u*rough K δ w^(p+2) := by
  let x := project K δ u w
  let R := rough K δ w
  have hx : |x| ≤ R := rough_project K δ hu w
  have hr : 1 ≤ R := rough_one _ _ _
  have hr' := zero_lt_one.trans_le hr
  have he := correction_error K β a.hQ.le w.1 hx hr (a.loading_bound (ball_band hu))
    (by linarith [a.small]) p
  have hd := a.hd
  have hB := a.hB
  have hg := tailCost_nonneg p
  have hw := weight_nonneg K u
  have hb := (bracket_bound K a.temp (a.spin hm) hd a.hq u).trans
    (mul_le_mul_of_nonneg_left (weight_energy K u) mgfCost_pos.le)
  have hl := (he.trans (mul_le_mul_of_nonneg_left hb (by positivity))).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (by omega : p ≤ p+2)) hg) (by positivity))
      le_rfl (mul_nonneg mgfCost_pos.le hw) (by positivity))
  have hp := pairs_pos p
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx p) hp.le)
    (a.bracket_defect hm hu.1) (abs_nonneg _) (by positivity)
  apply (abs_sub_le _ (pairs p*x^p*K.auxBracket β Q w.1 (loading K δ u)) _).trans
  apply (add_le_add hl _).trans
    (le_of_eq (show tailCost p*R^(p+2)*(4*(B*δ))*(mgfCost*rowWeight K u) +
      pairs p*R^p*(bracketCost B*δ*rowWeight K u*rough K δ w^2) =
      jumpTaylorCost B p*δ*rowWeight K u*rough K δ w^(p+2) by
      unfold R jumpTaylorCost; rw [pow_add]; ring))
  rw [show 2*pairs p*energy (K.apply u)*project K δ u w^p =
    pairs p*x^p*(2*energy (K.apply u)) by unfold x; ring,
    ← mul_sub,abs_mul,abs_mul,abs_pow,abs_of_pos hp]
  exact hh

end Kawasaki.Auxiliary
