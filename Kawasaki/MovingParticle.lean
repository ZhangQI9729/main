import Kawasaki.SwapPath
import Kawasaki.Form
import Kawasaki.Scales

/-! §5, l:path. Explicit finite-volume bound before substituting the powers of ε. -/
open Equiv Finset Real
noncomputable section
namespace Kawasaki.Kac
open SwapPath
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  (k : Kac G) (β : ℝ) (m : ℤ) (v : Fin 2 → G)
  {α B H : ℝ}

theorem translated_edges (hα : 0 < α) (g : Config G → ℝ) (a : Fin 2) (u : G) :
    (∑ x, ∑ σ, k.gibbs β m σ *
      (g (exch (x+u) (x+(u+v a)) σ) - g σ)^2) ≤
      (1 + exp (4 * |β|)) * (2 * α * k.form β m (bonds v) α g) := by
  simp_rw [← add_assoc]
  refine (sum_le_sum (fun x _ => k.edge_le β m g (x+u) (x+u+v a))).trans ?_
  rw [← mul_sum, form_eq, mul_div_cancel₀ _ (by positivity : 2 * α ≠ 0)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : ∑ x, k.edgeForm β m g (x+u) (x+u+v a) = ∑ x, k.edgeForm β m g x (x+v a) :=
    Equiv.sum_comp (Equiv.addRight u) (fun x => k.edgeForm β m g x (x+v a))
  rw [he, Fintype.sum_prod_type]
  exact sum_le_sum fun x _ => single_le_sum (f := fun b =>
    k.edgeForm β m g x (x+v b)) (fun _ _ => k.edgeForm_nonneg _ _ _ _ _) (mem_univ a)

def factor (β B H D : ℝ) :=
  exp (|β| * (D * (2 * H + B * D) / 2)) * (1 + exp (4 * |β|))

theorem factor_pos (β B H D : ℝ) : 0 < factor β B H D := by
  unfold factor; positivity

theorem elementary_move (hα : 0 < α) (hB : ∀ x y, k.K x y ≤ B) (hb : 0 ≤ B)
    (hh : 0 ≤ H) (d : ℕ) (g : Config G → ℝ) (a : Fin 2) :
    Move (k.goodWeight β m H) g d (v a)
      √(factor β B H (4 * d) * (2 * α * k.form β m (bonds v) α g)) := by
  intro P hp u
  apply Real.sqrt_le_sqrt
  rw [Fintype.sum_prod_type, factor, mul_assoc (exp _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (k.translated_edges β m v hα g a u) (exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  exact k.transport β m hB hb hh (P x) (hp x)
    (f := fun σ => (g (exch (x+u) (x+(u+v a)) σ) - g σ)^2) (fun _ => sq_nonneg _)

/-- For |i|, |j| ≤ t² the displacement cost is bounded by a multiple of t⁴ α 𝓔.
The Gibbs exponent uses the smaller scale D = 16 t + 16. -/
theorem moving_particle (hα : 0 < α) (hB : ∀ x y, k.K x y ≤ B) (hb : 0 ≤ B)
    (hh : 0 ≤ H) {t : ℕ} (ht : 0 < t) {i j : ℤ} (hi : i.natAbs ≤ t^2)
    (hj : j.natAbs ≤ t^2) (g : Config G → ℝ) :
    (∑ x, ∑ σ, k.goodWeight β m H σ *
      (g (exch x (x+(i • v 0 + j • v 1)) σ) - g σ)^2) ≤
      1800 * t^4 * factor β B H (16*t + 16) * α * k.form β m (bonds v) α g := by
  let d := 4*t + 4
  have hc := two_axes (k.good_nonneg β m H) (sqrt_nonneg _) ht hi hj
    (k.elementary_move β m v hα hB hb hh d g 0)
    (k.elementary_move β m v hα hB hb hh d g 1)
  apply hc.cost.trans
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (factor_pos _ _ _ _).le
    (mul_nonneg (by positivity) (k.form_nonneg _ _ _ _ hα.le _)))]
  rw [show 4 * (d : ℝ) = 16 * (t : ℝ) + 16 by unfold d; push_cast; ring]
  exact le_of_eq (by ring)

theorem factor_bound {R D g c β₀ : ℝ} (hβ : |β| ≤ β₀)
    (hc : 0 ≤ c) (hr : 0 ≤ R) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (hdh : D * H ≤ 96 * g) (hdr : D * R ≤ 96 * g) :
    factor β (c * R^2) H D ≤ factor β₀ (c * g^2) g 96 := by
  have h0 : 0 ≤ β₀ := (abs_nonneg _).trans hβ
  unfold factor
  rw [abs_of_nonneg h0]
  refine mul_le_mul (exp_le_exp.mpr (mul_le_mul hβ ?_ (by positivity) h0))
    (add_le_add_right (exp_le_exp.mpr (by linarith)) _) (by positivity) (by positivity)
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hd hr) hdr 2) hc
  linarith

/-- e:moving. The constant is independent of ε, the sector, g and the two integer
coordinates of the displacement. The support condition only needs the outer bound 2L. -/
theorem moving_particle_scaled (hα : 0 < α) {β₀ c g₀ b ζ ε : ℝ} (hβ : |β| ≤ β₀)
    (hc : 0 ≤ c) (hg : 0 ≤ g₀) (hb : 1/2 ≤ b) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hζ : 0 ≤ ζ) (hz : ζ ≤ (7*b-3)/8)
    (hK : ∀ x y, k.K x y ≤ c * (rangeParam g₀ b ε)^2)
    {i j : ℤ} (hi : i.natAbs ≤ 2 * annulus b ε) (hj : j.natAbs ≤ 2 * annulus b ε)
    (g : Config G → ℝ) :
    (∑ x, ∑ σ, k.goodWeight β m (rangeParam g₀ b ε * ε ^ (-ζ)) σ *
      (g (exch x (x+(i • v 0 + j • v 1)) σ) - g σ)^2) / Fintype.card G ≤
      (115200 * factor β₀ (c * g₀^2) g₀ 96) * (annulus b ε : ℝ)^2 *
        (α / Fintype.card G) * k.form β m (bonds v) α g := by
  let L := annulus b ε
  let t := blocks L
  let R := rangeParam g₀ b ε
  let D := 16 * (t : ℝ) + 16
  have hr : 0 ≤ R := by unfold R rangeParam; positivity
  obtain ⟨ht, hlow, hhigh⟩ := block_bounds (annulus_pos hb hε h1)
  have hd : 0 ≤ D := by unfold D; positivity
  have hh : 0 ≤ R * ε ^ (-ζ) := by positivity
  have hf : factor β (c * R^2) (R * ε ^ (-ζ)) D ≤ factor β₀ (c * g₀^2) g₀ 96 :=
    factor_bound β hβ hc hr hd hh (blocks_field hb hε h1 hg hz)
      (by simpa using blocks_field hb hε h1 hg (hζ.trans hz))
  have ht4 : (t : ℝ)^4 ≤ 64 * (L : ℝ)^2 := by
    rw [show (t : ℝ)^4 = ((t : ℝ)^2)^2 by ring]
    exact (pow_le_pow_left₀ (sq_nonneg _) hhigh 2).trans (by unfold L; ring_nf; exact le_rfl)
  have hfirst := k.moving_particle β m v hα hK (by positivity) hh ht
    (hi.trans hlow) (hj.trans hlow) g
  apply (div_le_div_of_nonneg_right hfirst (Nat.cast_nonneg (Fintype.card G))).trans
  have hform := k.form_nonneg β m (bonds v) α hα.le g
  have hcost := mul_le_mul ht4 hf (factor_pos _ _ _ _).le (by positivity)
  refine le_trans (b := 1800 * ((64 * (L : ℝ)^2) * factor β₀ (c * g₀^2) g₀ 96) *
    α * k.form β m (bonds v) α g / Fintype.card G) ?_ (by unfold L; exact le_of_eq (by ring))
  rw [mul_assoc (1800:ℝ) ((blocks (annulus b ε) : ℝ)^4)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 1800)) hα.le) hform)
    (Nat.cast_nonneg _)

end Kawasaki.Kac

