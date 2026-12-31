import Kawasaki.MovingParticle
import Kawasaki.ExchangeEstimate

/-! §5, l:ibp. Annular averaging and the dual estimate for the residual. -/
open Finset Real
noncomputable section
namespace Kawasaki

theorem affine_sum {G : Type*} [Fintype G] {X t : G → ℝ} {a J b : ℝ}
    (ha : 0 ≤ a) (hj : 0 ≤ J) (h : ∀ x, |X x| ≤ 4 * (a * t x + b))
    (h2 : ∑ x, t x ^ 2 ≤ Fintype.card G * J^2) :
    ∑ x, |X x| ≤ Fintype.card G * (4 * (a * J + b)) := by
  refine (sum_le_sum fun x _ => h x).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have he := mul_le_mul_of_nonneg_left (sum_rms_le t hj h2) ha
  linarith

theorem average_bound {G : Type*} [Fintype G] [Nonempty G] (p φ : G → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1) (hφ : ∀ x, |φ x| ≤ 1)
    (X : G → G → ℝ) {C : ℝ} (h : ∀ z, p z ≠ 0 → ∑ x, |X z x| ≤ Fintype.card G * C) :
    |(∑ z, p z * ∑ x, φ x * X z x) / Fintype.card G| ≤ C := by
  rw [abs_div, abs_of_nonneg (show 0 ≤ (Fintype.card G : ℝ) by positivity), div_le_iff₀ (by positivity), mul_comm C]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ z, p z * (Fintype.card G * C) := by
      apply sum_le_sum
      intro z _
      rw [abs_mul, abs_of_nonneg (hp _)]
      by_cases h0 : p z = 0
      · simp [h0]
      apply mul_le_mul_of_nonneg_left _ (hp z)
      refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h z h0))
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hφ x)
    _ = _ := by rw [← sum_mul, hs, one_mul]

namespace Kac
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  (k : Kac G) (β : ℝ) (m : ℤ) (v : Fin 2 → G) (p φ : G → ℝ)
  (F : G → Config G → ℝ)

def endpoint (σ : Config G) :=
  (∑ x, φ x * F x σ * (k.eta β σ x - k.damp β σ x * k.barEta p β σ x)) / Fintype.card G

def endpointPair (g : Config G → ℝ) (z x : G) :=
  ∑ σ, k.gibbs β m σ * k.residualPair β x (x+z) σ *
    (F x σ / avg p (k.damp β σ) x * g σ)

theorem endpoint_identity (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1) (g : Config G → ℝ) :
    k.pair β m (k.endpoint β p φ F) g =
      (∑ z, p z * ∑ x, φ x * k.endpointPair β m p F g z x) / Fintype.card G := by
  simp only [pair, endpoint, k.residual_ratio p β hp hs, endpointPair, ← mul_div_assoc,
    div_mul_eq_mul_div, ← sum_div]
  simp only [sum_div, mul_sum, sum_mul]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext x
    rw [sum_comm]
  conv_lhs =>
    rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun σ _ => sum_congr rfl fun z _ => ?_
  ring

theorem good_step {α B₀ c g₀ b ζ ε : ℝ} (hα : 0 < α) (hβ : |β| ≤ B₀)
    (hc : 0 ≤ c) (hg₀ : 0 ≤ g₀) (hb : 1/2 ≤ b) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hζ : 0 ≤ ζ) (hz : ζ ≤ (7*b-3)/8)
    (hK : ∀ x y, k.K x y ≤ c * (rangeParam g₀ b ε)^2)
    {z : G} (hs : ∃ i j : ℤ, i.natAbs ≤ 2 * annulus b ε ∧
      j.natAbs ≤ 2 * annulus b ε ∧ z = i • v 0 + j • v 1)
    (g : Config G → ℝ) (hform : k.form β m (bonds v) α g ≤ 1) :
    ∑ x, rms (k.goodWeight β m (rangeParam g₀ b ε * ε ^ (-ζ)))
      (fun σ => g σ - g (exch x (x+z) σ)) ^ 2 ≤
      Fintype.card G * (√(115200 * factor B₀ (c * g₀^2) g₀ 96) *
        (annulus b ε : ℝ) * √(α / Fintype.card G))^2 := by
  obtain ⟨i,j,hi,hj,rfl⟩ := hs
  have h := k.moving_particle_scaled β m v hα hβ hc hg₀ hb hε h1 hζ hz hK hi hj g
  have hn : (0 : ℝ) < Fintype.card G := by positivity
  have hf := factor_pos B₀ (c * g₀^2) g₀ 96
  have ht := (div_le_iff₀ hn).mp (h.trans (mul_le_of_le_one_right (by positivity) hform))
  simp_rw [rms_sq (k.good_nonneg β m _), sub_sq_comm (g _) (g (exch _ _ _))]
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), mul_comm (Fintype.card G : ℝ)]
  exact ht

theorem lower_uniform {B₀ : ℝ} (hβ : |β| ≤ B₀) : lower B₀ ≤ lower β := by
  have h0 := (abs_nonneg _).trans hβ
  unfold lower
  rw [abs_of_nonneg h0]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (add_le_add_right (exp_le_exp.mpr (by linarith)) _)

/-- Quantitative local replacement, with separate inputs for the good-event
cost and for the exceptional mass. -/
theorem endpoint_general {α B₀ H S D E P J : ℝ}
    (hα : 0 < α) (hβ : |β| ≤ B₀)
    (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1) (hφ : ∀ x, |φ x| ≤ 1)
    (hsep : ∀ z, p z ≠ 0 → ∀ x, k.K x (x+z) = 0)
    (hu : ∀ z, p z ≤ P) (hS : 0 ≤ S) (hd : 0 ≤ D) (he : 0 ≤ E) (hj : 0 ≤ J)
    (hf : ∀ x, rms (k.gibbs β m) (F x) ≤ S)
    (hf4 : ∀ x, rms (k.gibbs β m) (fun σ => F x σ ^ 2) ≤ S^2)
    (hdf : ∀ z, p z ≠ 0 → ∀ x,
      rms (k.gibbs β m) (fun σ => F x σ - F x (exch x (x+z) σ)) ≤ D)
    (hm : ∑ σ, (k.gibbs β m σ - k.goodWeight β m H σ) ≤ E^4)
    (hmov : ∀ z, p z ≠ 0 → ∀ g, k.form β m (bonds v) α g ≤ 1 →
      ∑ x, rms (k.goodWeight β m H) (fun σ => g σ - g (exch x (x+z) σ))^2 ≤
        Fintype.card G * J^2) :
    k.resNorm β m (bonds v) α (k.endpoint β p φ F) ≤
      4 * ((lower B₀)⁻¹ * S * J + ((lower B₀)⁻¹ * (S*E) * (1 + exp (2*B₀)) +
        ((lower B₀)⁻¹ * D + (lower B₀)⁻¹ ^ 2 * (P * ((1+B₀)*4)) * S) * exp (2*B₀))) := by
  have hc := lower_pos B₀
  have hP := (hp 0).trans (hu 0)
  have hB := (abs_nonneg _).trans hβ
  apply k.resNorm_le β m (bonds v) α hα
  intro g hg
  have hf1 : k.form β m (bonds v) α g ≤ 1 := by linarith [k.pair_nonneg β m g]
  have hg1 : rms (k.gibbs β m) g ≤ 1 := by
    apply rms_le zero_le_one
    rw [← k.pair_sq]
    linarith [k.form_nonneg β m (bonds v) α hα.le g]
  rw [k.endpoint_identity β m p φ F hp hs]
  apply average_bound p φ hp hs hφ
  intro z hz
  apply affine_sum (by positivity) hj _ (hmov z hz g hf1)
  intro x
  rw [← add_assoc]
  refine k.exchange_estimate β m (hsep z hz x) hS hd he hc (by positivity)
    (fun σ => (lower_uniform β hβ).trans (k.avg_damp_lower p β hp hs σ x))
    (fun σ => ?_) hg1 ?_ (hf x) (hf4 x) (hdf z hz x) hm
  · exact (k.avg_damp_variation p β hp hu σ x x (x+z)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hP)
  · exact (k.swap_L2 β m hβ _ _ g).trans (mul_le_of_le_one_right (exp_pos _).le hg1)

def replacementConstant (B₀ c g₀ C : ℝ) :=
  let d := (lower B₀)⁻¹
  let R := exp (2*B₀)
  4 * (d * √(115200 * factor B₀ (c * g₀^2) g₀ 96) +
    (d * C * (1+R) + (d + d^2*C*((1+B₀)*4))*R))

/-- e:endpoint with the moment assumptions stated at the two orders used by
the argument. S absorbs the multiplier constants and the loss ε^(-ζ). -/
theorem endpoint_scaled {α B₀ c g₀ b ζ ε S C : ℝ}
    (hα : 0 < α) (hβ : |β| ≤ B₀) (hc : 0 ≤ c) (hg₀ : 0 ≤ g₀)
    (hb : 1/2 ≤ b) (hε : 0 < ε) (h1 : ε ≤ 1) (hζ : 0 ≤ ζ) (hz : ζ ≤ (7*b-3)/8)
    (hK : ∀ x y, k.K x y ≤ c * (rangeParam g₀ b ε)^2)
    (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1) (hφ : ∀ x, |φ x| ≤ 1)
    (hsep : ∀ z, p z ≠ 0 → ∀ x, k.K x (x+z) = 0)
    (hgeo : ∀ z, p z ≠ 0 → ∃ i j : ℤ, i.natAbs ≤ 2 * annulus b ε ∧
      j.natAbs ≤ 2 * annulus b ε ∧ z = i • v 0 + j • v 1)
    (hS : 0 ≤ S) (hC : 0 ≤ C) (hu : ∀ z, p z ≤ C * ((annulus b ε : ℝ)^2)⁻¹)
    (hf : ∀ x, rms (k.gibbs β m) (F x) ≤ S)
    (hf4 : ∀ x, rms (k.gibbs β m) (fun σ => F x σ ^ 2) ≤ S^2)
    (hdf : ∀ z, p z ≠ 0 → ∀ x,
      rms (k.gibbs β m) (fun σ => F x σ - F x (exch x (x+z) σ)) ≤
        S * ((annulus b ε : ℝ)^2)⁻¹)
    (hm : ∑ σ, (k.gibbs β m σ - k.goodWeight β m (rangeParam g₀ b ε * ε ^ (-ζ)) σ) ≤
      (C * ((annulus b ε : ℝ)^2)⁻¹)^4) :
    k.resNorm β m (bonds v) α (k.endpoint β p φ F) ≤
      replacementConstant B₀ c g₀ C * S *
        (((annulus b ε : ℝ)^2)⁻¹ + annulus b ε * √(α / Fintype.card G)) := by
  let A := √(115200 * factor B₀ (c * g₀^2) g₀ 96)
  let L : ℝ := annulus b ε
  let U := (L^2)⁻¹
  let V := L * √(α / Fintype.card G)
  let d := (lower B₀)⁻¹
  let R := exp (2*B₀)
  let T := d*C*(1+R) + (d + d^2*C*((1+B₀)*4))*R
  have hB := (abs_nonneg _).trans hβ
  have hl : 0 ≤ L := Nat.cast_nonneg _
  have hL := lower_pos B₀
  have hT : 0 ≤ T := by unfold T d R; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have h0 : 0 ≤ d * A := by unfold d A; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hmov := fun z h => k.good_step β m v hα hβ hc hg₀ hb hε h1 hζ hz hK (hgeo z h)
  refine (k.endpoint_general β m v p φ F hα hβ hp hs hφ hsep hu hS
    (by positivity) (by positivity) (by positivity) hf hf4 hdf hm hmov).trans ?_
  have hmix : d * A * V + T * U ≤ (d*A + T) * (U+V) := by
    nlinarith only [mul_nonneg h0 hU, mul_nonneg hT hV]
  refine le_trans (b := 4*S*(d*A*V + T*U)) ?_
    ((mul_le_mul_of_nonneg_left hmix (by positivity)).trans (le_of_eq ?_))
  · unfold T U V R L d A
    exact le_of_eq (by ring)
  · unfold replacementConstant T U V R L d A
    ring

end Kac
end Kawasaki

