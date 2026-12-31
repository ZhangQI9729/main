import Kawasaki.CurrentEstimate
import Kawasaki.ScalePowers

/-! §5, p:current on the odd tori. The finite-volume assumptions record exactly
which kernel and thermal estimates are used. No convergence of currents is an input. -/
open Finset Real Filter
open scoped Topology
noncomputable section
namespace Kawasaki
open Kac

theorem Kac.replacementConstant_nonneg {B₀ c g₀ C : ℝ} (hb : 0 ≤ B₀) (hc : 0 ≤ C) :
    0 ≤ replacementConstant B₀ c g₀ C := by
  have ht := lower_pos B₀
  unfold replacementConstant
  dsimp only
  positivity

/-- Physical and moment inputs of §5 at a given mesh for a single direction. -/
structure CurrentInputs {N : ℕ} (k : Kac (Grid N)) (β : ℝ) (m : ℤ)
    (p : Grid N → ℝ) (a : Grid N) (g₀ b ζ c C M : ℝ) (n : ℕ)
    (W : Config (Grid N) → ℝ) : Prop where
  kac : ∀ x y, k.K x y ≤ c * (rangeParam g₀ b (mesh N))^2
  nonneg : ∀ z, 0 ≤ p z
  sum : ∑ z, p z = 1
  sep : ∀ z, p z ≠ 0 → ∀ x, k.K x (x+z) = 0
  sepL : ∀ z, p z ≠ 0 → ∀ x, k.K (x+a) (x+z) = 0 ∧ x+a ≠ x+z
  sepR : ∀ z, p z ≠ 0 → ∀ y, k.K (y-a) (y+z) = 0 ∧ y-a ≠ y+z
  support : ∀ z, p z ≠ 0 → ∃ i j : ℤ, i.natAbs ≤ 2 * annulus b (mesh N) ∧
      j.natAbs ≤ 2 * annulus b (mesh N) ∧ z = i • axes N 0 + j • axes N 1
  upper : ∀ z, p z ≤ C * ((annulus b (mesh N) : ℝ)^2)⁻¹
  thermal : k.Thermal β p a (rangeParam g₀ b (mesh N)) (annularError g₀ b (mesh N)) W
  moment : rms (k.gibbs β m) (fun σ => W σ ^ 6) ≤ M * mesh N ^ (-ζ)
  high : ∑ σ, k.gibbs β m σ * (k.maxField σ)^n ≤
      C^4 * (rangeParam g₀ b (mesh N) * mesh N ^ (-ζ/2))^n

variable {a₀ d₀ g₀ b ζ c C M : ℝ} {n N : ℕ}

def scaledCurrentError (k : Kac (Grid N)) (β : ℝ) (a : Grid N) (a₀ d₀ b : ℝ)
    (full : Bool) (φ : Grid N → ℝ) (σ : Config (Grid N)) :=
  mesh N^3 / (accel a₀ b (mesh N) * amplitude d₀ b (mesh N)) *
    ∑ x, φ x * k.currentErr β full x (x+a) σ

theorem scaledCurrent_eq (k : Kac (Grid N)) (β : ℝ) (a : Grid N)
    (full : Bool) (φ : Grid N → ℝ) :
    scaledCurrentError k β a a₀ d₀ b full φ =
      currentScale a₀ d₀ b (mesh N) • k.currentAverage β a full φ := by
  ext σ
  simp only [scaledCurrentError, currentScale, Pi.smul_apply, smul_eq_mul, currentAverage,
    ← mesh_card]
  have hn : (0 : ℝ) < Fintype.card (Grid N) := by positivity
  simp only [div_eq_mul_inv]
  rw [show ∀ x y z : ℝ, (x * Fintype.card (Grid N)) * y * (z * (Fintype.card (Grid N) : ℝ)⁻¹) =
    x*y*z from fun _ _ _ => by field_simp]

theorem CurrentInputs.bound {k : Kac (Grid N)} {β : ℝ} {m : ℤ} {p : Grid N → ℝ}
    {a : Grid N} {W : Config (Grid N) → ℝ} (h : CurrentInputs k β m p a g₀ b ζ c C M n W)
    (ha : 0 < a₀) (hd : 0 < d₀) (hg : 0 < g₀)
    (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hζ : 0 ≤ ζ) (hz : ζ ≤ (7*b-3)/8)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hM : 1 ≤ M) (hn : 8 ≤ ζ/2*n)
    (full : Bool) (φ : Grid N → ℝ) (hφ : ∀ x, |φ x| ≤ 1) :
    k.resNorm β m (bonds (axes N)) (accel a₀ b (mesh N))
      (scaledCurrentError k β a a₀ d₀ b full φ) ≤
      currentCoefficient a₀ d₀ g₀ (replacementConstant 2 c g₀ C) (multScale C) *
        M * mesh N ^ (lossExponent b - ζ) := by
  have he := mesh_pos N
  have h1 := mesh_le_one N
  have hα : 0 < accel a₀ b (mesh N) := by unfold accel; positivity
  have hγ : 0 < rangeParam g₀ b (mesh N) := by unfold rangeParam; positivity
  have htail := k.bad_mass_annulus β m hγ hb hb' he h1 hn h.high
  have hu : 1 ≤ M * mesh N ^ (-ζ) := one_le_mul_of_one_le_of_one_le hM
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos he h1 (neg_nonpos.mpr hζ))
  have hh := current_estimate m (axes N) hα hc hg.le hb he h1 hζ hz
    h.kac h.nonneg h.sum h.sep h.sepL h.sepR h.support hC h.upper
    h.thermal hu h.moment htail full φ hφ
  dsimp only at hh
  rw [mesh_card] at hh
  rw [scaledCurrent_eq, k.resNorm_smul β m _ hα, abs_of_pos (scale_positive ha hd he b)]
  exact (mul_le_mul_of_nonneg_left hh (scale_positive ha hd he b).le).trans
    (scale_errors ha hd hg hb he h1 (replacementConstant_nonneg (by norm_num) hC)
      (multScale_pos hC).le (zero_le_one.trans hM) ζ)

theorem current_uniform (size : ℕ → ℕ) (hsize : Tendsto size atTop atTop)
    {k : ∀ N, Kac (Grid (size N))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {p : ∀ N, Grid (size N) → ℝ} {a : ∀ N, Grid (size N)} {W : ∀ N, Config (Grid (size N)) → ℝ}
    (ha : 0 < a₀) (hd : 0 < d₀) (hg : 0 < g₀)
    (hb : 1/2 ≤ b) (hb' : b < 1) (hζ : 0 < ζ) (hz : ζ < (7*b-3)/8)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hM : 1 ≤ M) (hn : 8 ≤ ζ/2*n)
    (h : ∀ᶠ N in atTop, CurrentInputs (k N) (β N) (m N) (p N) (a N) g₀ b ζ c C M n (W N)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop, ∀ full : Bool, ∀ φ : Grid (size N) → ℝ, (∀ x, |φ x| ≤ 1) →
      (k N).resNorm (β N) (m N) (bonds (axes (size N))) (accel a₀ b (mesh (size N)))
        (scaledCurrentError (k N) (β N) (a N) a₀ d₀ b full φ) < δ := by
  intro δ hδ
  have ht := (mesh_pow (by unfold lossExponent; linarith : 0 < lossExponent b - ζ)).const_mul
    (currentCoefficient a₀ d₀ g₀ (replacementConstant 2 c g₀ C) (multScale C) * M)
  rw [mul_zero] at ht
  filter_upwards [h, (ht.comp hsize).eventually (gt_mem_nhds hδ)] with N hN hlt
  exact fun full φ hφ => (hN.bound ha hd hg hb hb'.le hζ.le hz.le hc hC hM hn full φ hφ).trans_lt hlt

end Kawasaki

