import Kawasaki.CurrentLocal
import Kawasaki.Exceptional

/-! §5, p:current. Pointwise control is converted into the two moment estimates
required for the endpoint replacement. W is a common envelope for the thermal
quantities in l:ann, divided by their respective scales. -/
open Finset Real
noncomputable section
namespace Kawasaki

theorem rms_powers {I : Type*} [Fintype I] {w W : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hW : ∀ i, 1 ≤ W i) {M : ℝ}
    (hM : rms w (fun i => W i ^ 6) ≤ M) {n : ℕ} (hn : n ≤ 6) :
    rms w (fun i => W i ^ n) ≤ M := by
  refine (rms_mono hw fun i => ?_).trans hM
  rw [abs_pow, abs_pow]
  exact pow_le_pow_right₀ ((hW _).trans (le_abs_self _)) hn

theorem rms_multiplier {I : Type*} [Fintype I] {w W F : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hW : ∀ i, 1 ≤ W i) {M : ℝ} (hm : 1 ≤ M)
    (hM : rms w (fun i => W i ^ 6) ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ i, |F i| ≤ c * W i) :
    rms w F ≤ c * M ∧ rms w (fun i => F i ^ 2) ≤ (c * M)^2 := by
  constructor
  · apply (rms_dominate hw hc (g := W)
      (fun i => (hF i).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc))).trans
    exact mul_le_mul_of_nonneg_left (by simpa using rms_powers hw hW hM (by decide : 1 ≤ 6)) hc
  · rw [mul_pow]
    apply (rms_dominate hw (sq_nonneg c) (g := fun i => W i ^ 2) ?_).trans
    · exact mul_le_mul_of_nonneg_left ((rms_powers hw hW hM (by decide)).trans
        (by nlinarith)) (sq_nonneg _)
    · intro i
      rw [abs_of_nonneg (sq_nonneg (W i)), ← mul_pow]
      exact abs_pow_bound (hF i) _

namespace Kac
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {k : Kac G} {β : ℝ} {p : G → ℝ} {a : G}
  {γ u M : ℝ} {W : Config G → ℝ}

structure Thermal (k : Kac G) (β : ℝ) (p : G → ℝ) (a : G) (γ u : ℝ)
    (W : Config G → ℝ) : Prop where
  temp : |β| ≤ 2
  g0 : 0 ≤ γ
  g1 : γ ≤ 1
  u0 : 0 ≤ u
  u1 : u ≤ 1
  one : ∀ σ, 1 ≤ W σ
  field : ∀ σ x, |k.field σ x| ≤ γ * W σ
  bar : ∀ σ x, |k.barEta p β σ x| ≤ γ * W σ * u
  entry : ∀ σ x, |k.K x (x+a)| ≤ γ^2 * W σ
  difference : ∀ σ x, |k.corrected σ x (x+a)| ≤ γ^2 * W σ

omit [DecidableEq G] in
theorem Thermal.W_nonneg (h : k.Thermal β p a γ u W) (σ : Config G) :
    0 ≤ W σ := zero_le_one.trans (h.one σ)

theorem Thermal.remainder (h : k.Thermal β p a γ u W) (full : Bool)
    (x : G) (σ : Config G) :
    |k.currentRem β p full x (x+a) σ| ≤ 500 * (γ^6 + γ^4*u) * W σ ^ 6 := by
  have hg := h.g0
  have hw := h.W_nonneg σ
  have hu := h.u0
  have ht : γ^2 * W σ ≤ (γ * W σ)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [h.one σ]) (sq_nonneg _)
  refine (k.currentRem_bound β p h.temp full x (x+a) σ h.u1 hu (h.field σ _)
    (h.field σ _) ((h.entry σ _).trans ht) ((h.difference σ _).trans ht)
    (h.bar σ _) (h.bar σ _)).trans ?_
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h.one σ) (by decide : 4 ≤ 6))
    (show 0 ≤ γ^4 * u by positivity)
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_of_le_one hg h.g1 (by decide : 4 ≤ 5))
    (pow_le_pow_right₀ (h.one σ) (by decide : 5 ≤ 6)) (by positivity) (by positivity)) hu
  linarith only [h4,h5,show 0 ≤ γ^6 * W σ ^ 6 by positivity,
    show 0 ≤ γ^4*u*W σ^6 by positivity]

def multScale (C : ℝ) := 20 + 48*C / lower 2

theorem multScale_ge {C : ℝ} (hC : 0 ≤ C) : 20 ≤ multScale C := by
  have hl := lower_pos 2
  exact le_add_of_nonneg_right (by positivity)

theorem multScale_pos {C : ℝ} (hC : 0 ≤ C) : 0 < multScale C :=
  lt_of_lt_of_le (by norm_num) (multScale_ge hC)

omit [DecidableEq G] in
theorem Thermal.multipliers (h : k.Thermal β p a γ u W)
    (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1) {C : ℝ} (hC : 0 ≤ C)
    (full : Bool) (x : G) (σ : Config G) :
    |k.leftMult β full x (x+a) σ| ≤ multScale C * γ^2 * W σ ∧
    |k.rightMult β p full x (x+a) σ| ≤ multScale C * γ^2 * W σ := by
  have hl : 20 * (γ^2 * W σ) ≤ multScale C * γ^2 * W σ := by
    rw [mul_assoc (multScale _)]
    exact mul_le_mul_of_nonneg_right (multScale_ge hC)
      (mul_nonneg (sq_nonneg _) (h.W_nonneg σ))
  exact ⟨(k.leftMult_bound β h.temp full x _ σ (h.entry σ x) (h.difference σ x)).trans hl,
    (k.rightMult_bound β p h.temp hp hs full x _ σ (h.entry σ x) (h.difference σ x)).trans hl⟩

theorem Thermal.right_change (h : k.Thermal β p a γ u W)
    (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1) {C U : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hu : ∀ z, p z ≤ C * U) (full : Bool)
    (x z : G) (hx : k.K x z = 0) (hy : k.K (x+a) z = 0) (hne : x ≠ z)
    (σ : Config G) :
    |k.rightMult β p full x (x+a) σ - k.rightMult β p full x (x+a) (exch (x+a) z σ)| ≤
      (multScale C * γ^2 * U) * W σ := by
  have hlo := lower_pos 2
  have hc : 2 * (2 * (C * U * ((1 + |β|) * 4)) / lower β) ≤ multScale C * U := by
    have hq : 2 * (C * U * ((1 + |β|) * 4)) ≤ 24 * C * U := by
      have hβ := h.temp
      nlinarith only [mul_le_mul_of_nonneg_left hβ (mul_nonneg hC hU)]
    refine (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hq hlo
      (lower_uniform β h.temp)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    unfold multScale
    rw [add_mul, show 2 * (24 * C * U / lower 2) = 48 * C / lower 2 * U by ring]
    exact le_add_of_nonneg_left (by positivity)
  have hM := multScale_pos hC
  exact (k.rightMult_exch β p hx hy hne h.temp hp hs hu full σ).trans
    ((mul_le_mul hc (h.difference σ x) (abs_nonneg _) (by positivity)).trans
      (le_of_eq (by ring)))

end Kac
end Kawasaki

