import Kawasaki.CurrentMoments
import Kawasaki.DualBounds

/-! §5, p:current. Finite-volume bound with constants independent of the test
weights and of the volume. Both choices of the current error are covered. -/
open Finset Real
noncomputable section
namespace Kawasaki.Kac
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  (k : Kac G) (β : ℝ) (m : ℤ) (v : Fin 2 → G) (p : G → ℝ) (a : G)

def currentAverage (full : Bool) (φ : G → ℝ) (σ : Config G) :=
  (∑ x, φ x * k.currentErr β full x (x+a) σ) / Fintype.card G

theorem current_split (full : Bool) (φ : G → ℝ) :
    k.currentAverage β a full φ =
      k.endpoint β p φ (fun x => k.leftMult β full x (x+a)) +
      k.endpoint β p (fun y => φ (y-a)) (fun y => k.rightMult β p full (y-a) y) +
      (fun σ => (∑ x, φ x * k.currentRem β p full x (x+a) σ) / Fintype.card G) := by
  funext σ
  simp only [currentAverage, endpoint, Pi.add_apply, ← add_div]
  rw [← Equiv.sum_comp (Equiv.addRight a) (fun y => φ (y-a) *
    k.rightMult β p full (y-a) y σ * (k.eta β σ y - k.damp β σ y * k.barEta p β σ y)),
    ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, currentRem, residual]
  ring

variable {k β p a} {α γ u M : ℝ} {W : Config G → ℝ}

theorem Thermal.current_dual (h : k.Thermal β p a γ u W)
    (hα : 0 < α) (hM : rms (k.gibbs β m) (fun σ => W σ ^ 6) ≤ M)
    (full : Bool) (φ : G → ℝ) (hφ : ∀ x, |φ x| ≤ 1) {L : ℝ}
    (hleft : k.resNorm β m (bonds v) α (k.endpoint β p φ
      (fun x => k.leftMult β full x (x+a))) ≤ L)
    (hright : k.resNorm β m (bonds v) α (k.endpoint β p (fun y => φ (y-a))
      (fun y => k.rightMult β p full (y-a) y)) ≤ L) :
    k.resNorm β m (bonds v) α (k.currentAverage β a full φ) ≤
      2 * L + 500 * (γ^6 + γ^4*u) * M := by
  rw [k.current_split β p a full φ, two_mul]
  have hu := h.u0
  have hr : 0 ≤ 500 * (γ^6 + γ^4*u) := by positivity
  refine (k.resNorm_add β m (bonds v) hα _ _).trans (add_le_add
    ((k.resNorm_add β m (bonds v) hα _ _).trans (add_le_add hleft hright)) ?_)
  refine (k.resNorm_average β m (bonds v) hα φ hφ _ hr ?_).trans
    (mul_le_mul_of_nonneg_left hM hr)
  exact fun x σ => (h.remainder full x σ).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hr)

variable {c g₀ b ε ζ C : ℝ}

theorem current_estimate
    (hα : 0 < α) (hc : 0 ≤ c) (hg₀ : 0 ≤ g₀)
    (hb : 1/2 ≤ b) (hε : 0 < ε) (h1 : ε ≤ 1) (hζ : 0 ≤ ζ) (hz : ζ ≤ (7*b-3)/8)
    (hK : ∀ x y, k.K x y ≤ c * (rangeParam g₀ b ε)^2)
    (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1)
    (hsep : ∀ z, p z ≠ 0 → ∀ x, k.K x (x+z) = 0)
    (hsepL : ∀ z, p z ≠ 0 → ∀ x, k.K (x+a) (x+z) = 0 ∧ x+a ≠ x+z)
    (hsepR : ∀ z, p z ≠ 0 → ∀ y, k.K (y-a) (y+z) = 0 ∧ y-a ≠ y+z)
    (hgeo : ∀ z, p z ≠ 0 → ∃ i j : ℤ, i.natAbs ≤ 2 * annulus b ε ∧
      j.natAbs ≤ 2 * annulus b ε ∧ z = i • v 0 + j • v 1)
    (hC : 0 ≤ C) (hu : ∀ z, p z ≤ C * ((annulus b ε : ℝ)^2)⁻¹)
    (ht : k.Thermal β p a (rangeParam g₀ b ε) u W)
    (hm : 1 ≤ M) (hM : rms (k.gibbs β m) (fun σ => W σ ^ 6) ≤ M)
    (htail : ∑ σ, (k.gibbs β m σ - k.goodWeight β m (rangeParam g₀ b ε * ε ^ (-ζ)) σ) ≤
      (C * ((annulus b ε : ℝ)^2)⁻¹)^4)
    (full : Bool) (φ : G → ℝ) (hφ : ∀ x, |φ x| ≤ 1) :
    let γ := rangeParam g₀ b ε
    k.resNorm β m (bonds v) α (k.currentAverage β a full φ) ≤
      2 * (replacementConstant 2 c g₀ C * (multScale C * γ^2 * M) *
        (((annulus b ε : ℝ)^2)⁻¹ + annulus b ε * √(α / Fintype.card G))) +
        500 * (γ^6 + γ^4*u) * M := by
  let A := multScale C * (rangeParam g₀ b ε)^2
  let U := ((annulus b ε : ℝ)^2)⁻¹
  have h0 := multScale_pos hC
  have ha : 0 ≤ A := by unfold A; positivity
  have hm0 : 0 ≤ M := zero_le_one.trans hm
  have hU : 0 ≤ U := by unfold U; positivity
  have hw := k.gibbs_nonneg β m
  let left := fun x => k.leftMult β full x (x+a)
  let right := fun y => k.rightMult β p full (y-a) y
  have hL (x : G) (σ : Config G) : |left x σ| ≤ A * W σ :=
    (ht.multipliers hp hs hC full x σ).1
  have hR (y : G) (σ : Config G) : |right y σ| ≤ A * W σ := by
    simpa only [sub_add_cancel] using (ht.multipliers hp hs hC full (y-a) σ).2
  have hL2 (x) := rms_multiplier hw ht.one hm hM ha (hL x)
  have hR2 (y) := rms_multiplier hw ht.one hm hM ha (hR y)
  apply ht.current_dual m v hα hM full φ hφ
  · refine k.endpoint_scaled β m v p φ left hα ht.temp hc hg₀ hb hε h1 hζ hz hK
      hp hs hφ hsep hgeo (mul_nonneg ha hm0) hC hu
      (fun x => (hL2 x).1) (fun x => (hL2 x).2) ?_ htail
    intro z hz' x
    obtain ⟨hy,hne⟩ := hsepL z hz' x
    simp only [left, k.leftMult_exch β (hsep z hz' x) hy hne, sub_self]
    simp only [rms, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sum_const_zero, sqrt_zero]
    exact mul_nonneg (mul_nonneg ha hm0) hU
  · refine k.endpoint_scaled β m v p (fun y => φ (y-a)) right hα ht.temp hc hg₀ hb hε h1
      hζ hz hK hp hs (fun y => hφ (y-a)) hsep hgeo (mul_nonneg ha hm0) hC hu
      (fun y => (hR2 y).1) (fun y => (hR2 y).2) ?_ htail
    intro z hz' y
    obtain ⟨hx,hne⟩ := hsepR z hz' y
    have hy : k.K (y-a+a) (y+z) = 0 := by rw [sub_add_cancel]; exact hsep z hz' y
    have hdiff (σ) : |right y σ - right y (exch y (y+z) σ)| ≤ A * U * W σ := by
      simpa only [sub_add_cancel] using
        ht.right_change hp hs hC hU hu full (y-a) (y+z) hx hy hne σ
    have hW : rms (k.gibbs β m) W ≤ M := by
      simpa using rms_powers hw ht.one hM (by decide : 1 ≤ 6)
    refine (rms_dominate hw (mul_nonneg ha hU) (g := W) (fun σ =>
      (hdiff σ).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg ha hU)))).trans ?_
    exact (mul_le_mul_of_nonneg_left hW (mul_nonneg ha hU)).trans
      (le_of_eq (mul_right_comm A U M))

end Kawasaki.Kac

