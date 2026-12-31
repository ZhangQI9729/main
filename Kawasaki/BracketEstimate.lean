import Kawasaki.BracketLocal

/-! Dual norm estimate for the normalized quadratic jump rates. -/
open Finset Real
noncomputable section
namespace Kawasaki
open Kac
variable {a g b ζ c C M ε : ℝ} {n N : ℕ}

theorem axes_ne_zero (hN : 0 < N) (i : Fin 2) : axes N i ≠ 0 := by
  haveI : Fact (1 < 2*N+1) := ⟨by omega⟩
  unfold axes
  split <;> simp

theorem bracket_power (ha : 0 < a) (hb : 1/2 ≤ b) (hb' : b ≤ 1) (he : 0 < ε) (h1 : ε ≤ 1) :
    ((annulus b ε : ℝ)^2)⁻¹ + annulus b ε * √(accel a b ε / (ε^2)⁻¹) ≤
      (4+√a) * ε^b := by
  rw [add_mul,acceleration_power he ha.le]
  apply add_le_add
  · exact (annulus_inverse hb he h1).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge he h1 (by linarith)) (by norm_num))
  · apply (mul_le_mul_of_nonneg_right
      (Nat.floor_le (by positivity : 0 ≤ ε^(-(3+b)/4))) (by positivity)).trans
    rw [mul_left_comm,← Real.rpow_add he]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge he h1 (by linarith))
      (sqrt_nonneg _)

theorem CurrentInputs.bracket {k : Kac (Grid N)} {β : ℝ} {m : ℤ} {p : Grid N → ℝ}
    {v : Grid N} {W : Config (Grid N) → ℝ} (h : CurrentInputs k β m p v g b ζ c C M n W)
    (ha : 0 < a) (hg : 0 < g) (hb : 1/2 ≤ b) (hb' : b ≤ 1)
    (hz : 0 ≤ ζ) (hz' : ζ ≤ (7*b-3)/8)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hM : 1 ≤ M) (hn : 8 ≤ ζ/2*n) (hv : v ≠ 0)
    (φ : Grid N → ℝ) (hφ : ∀ x, |φ x| ≤ 1) :
    k.resNorm β m (bonds (axes N)) (accel a b (mesh N)) (k.bracketAverage β v φ) ≤
      (replacementConstant 2 c g C * (4+√a) + 8*g)*M*mesh N ^ (b-ζ) := by
  have he := mesh_pos N
  have h1 := mesh_le_one N
  have hα : 0 < accel a b (mesh N) := by unfold accel; positivity
  have hγ : 0 < rangeParam g b (mesh N) := by unfold rangeParam; positivity
  have htail := k.bad_mass_annulus β m hγ hb hb' he h1 hn h.high
  have hU : 1 ≤ M * mesh N ^ (-ζ) := one_le_mul_of_one_le_of_one_le hM
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos he h1 (neg_nonpos.mpr hz))
  have hU' := zero_le_one.trans hU
  have hF (x : Grid N) := rms_multiplier (k.gibbs_nonneg β m) h.thermal.one hU h.moment
    (show (0:ℝ) ≤ 1 from zero_le_one)
    (F := fun σ => spin σ (x+v)) (fun σ => by rw [spin_abs,one_mul]; exact h.thermal.one σ)
  simp only [one_mul] at hF
  have hB := k.endpoint_scaled β m (axes N) p φ (fun x σ => spin σ (x+v)) hα
    h.thermal.temp hc hg.le hb he h1 hz hz' h.kac h.nonneg h.sum hφ h.sep h.support hU' hC
    h.upper (fun x => (hF x).1) (fun x => (hF x).2) (by
      intro z hz x
      have hne : x+v ≠ x := by simpa using hv
      simp only [spin_exch,Equiv.swap_apply_of_ne_of_ne hne (h.sepL z hz x).2,sub_self,rms,
        ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sum_const_zero,sqrt_zero]
      exact mul_nonneg hU' (by positivity)) htail
  rw [mesh_card] at hB
  have hR := replacementConstant_nonneg (c := c) (g₀ := g) (by norm_num : (0:ℝ) ≤ 2) hC
  have hW : rms (k.gibbs β m) W ≤ M * mesh N ^ (-ζ) := by
    simpa using rms_powers (k.gibbs_nonneg _ _) h.thermal.one h.moment (by decide : 1 ≤ 6)
  rw [k.bracket_split β p v]
  apply (k.resNorm_sub _ _ _ hα _ _).trans
  refine (add_le_add ((k.resNorm_average β m _ hα φ hφ _ (by positivity :
      0 ≤ 8 * rangeParam g b (mesh N)) (fun x σ => h.thermal.bracket_rem x σ)).trans
      (mul_le_mul_of_nonneg_left hW (by positivity)))
    (hB.trans (mul_le_mul_of_nonneg_left (bracket_power ha hb hb' he h1)
      (mul_nonneg hR hU')))).trans ?_
  rw [rangeParam,sub_eq_add_neg b ζ, Real.rpow_add he]
  exact le_of_eq (by ring)

end Kawasaki
