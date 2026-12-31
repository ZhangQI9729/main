import Kawasaki.Drift

/-! §6, e:drift0. Quantitative bounds for the two terms left by drift_split. -/
open Finset Real Filter
open scoped Topology
noncomputable section
namespace Kawasaki
open Kac
namespace Kac
variable {I : Type*} [Fintype I] (k : Kac I)

theorem apply_bounded {f : I → ℝ} {L : ℝ} (hf : ∀ x, |f x| ≤ L) (x : I) :
    |k.apply f x| ≤ L := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, k.K x j * L := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (k.nonneg x j)]
      exact mul_le_mul_of_nonneg_left (hf j) (k.nonneg x j)
    _ = _ := by rw [← sum_mul, k.mass, one_mul]

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : Kac G}
  {β q γ u L : ℝ} {p : G → ℝ} {a : G} {W : Config G → ℝ}

theorem Thermal.cube (h : k.Thermal β p a γ u W) {x : G} (hq : k.K x (x+a) = q)
    (σ : Config G) :
    |(k.fieldPlus q σ x)^3 - (k.field σ x)^3| ≤ 7 * γ^4 * W σ ^ 6 := by
  have hw := h.W_nonneg σ
  have hg := h.g0
  have hf := h.field σ x
  have hs : |q * spin σ x| ≤ γ^2 * W σ := by
    rw [abs_mul, spin_abs, mul_one, ← hq]; exact h.entry σ x
  have hp : |k.fieldPlus q σ x| ≤ 2 * (γ * W σ) :=
    (abs_sum_bound hf hs).trans (by
      nlinarith [mul_le_mul_of_nonneg_right (show γ^2 ≤ γ by nlinarith [h.g1]) hw])
  have hd : |k.fieldPlus q σ x - k.field σ x| ≤ γ^2 * W σ := by
    rw [fieldPlus, add_sub_cancel_left]; exact hs
  rw [show (k.fieldPlus q σ x)^3 - (k.field σ x)^3 =
    (k.fieldPlus q σ x - k.field σ x) * ((k.fieldPlus q σ x)^2 +
      k.fieldPlus q σ x * k.field σ x + (k.field σ x)^2) by ring]
  exact (abs_prod_bound hd (abs_sum_bound (abs_sum_bound (abs_pow_bound hp 2)
    (abs_prod_bound hp hf)) (abs_pow_bound hf 2))).trans (by
      have hpow := pow_le_pow_right₀ (h.one σ) (by decide : 3 ≤ 6)
      linarith only [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ γ^4)])

variable [DecidableEq G]

theorem Thermal.cube_bound (h : k.Thermal β p a γ u W) (m : ℤ)
    (v : Fin 2 → G) {α δ ε M : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hq : ∀ x, k.K x (x+a) = q) (hM : rms (k.gibbs β m) (fun σ => W σ ^ 6) ≤ M)
    (φ : G → ℝ) (hφ : ∀ x, |lap ε v φ x| ≤ L) :
    k.resNorm β m (bonds v) α (k.cubeCorrection β q v ε α δ φ) ≤
      10 * (ε^4 * Fintype.card G / (α * δ)) * γ^4 * L * M := by
  have hL := (abs_nonneg _).trans (hφ 0)
  have hR : 0 ≤ 10 * (ε^4 * Fintype.card G / (α * δ)) * γ^4 * L := by positivity
  apply (k.resNorm_rms β m (bonds v) hα _).trans
  refine (rms_dominate (k.gibbs_nonneg _ _) hR ?_).trans (mul_le_mul_of_nonneg_left hM hR)
  intro σ
  have hsum : |gridPair ε
      (fun x => k.fieldPlus q σ x ^ 3 - k.field σ x ^ 3) (k.apply (lap ε v φ))| ≤
      ε^2 * (Fintype.card G * (7*γ^4*W σ^6*L)) := by
    rw [gridPair, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 := sum_le_sum (s := univ) fun x _ =>
      abs_prod_bound (h.cube (hq x) σ) (k.apply_bounded hφ x)
    simpa only [sum_const, card_univ, nsmul_eq_mul] using h1
  have hcoeff : |ε^2 * β^3 / (6*α*δ)| ≤ ε^2 * 8 / (6*α*δ) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 6*α*δ), abs_mul, abs_of_nonneg (sq_nonneg ε)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((abs_pow_bound h.temp 3).trans (by norm_num)) (sq_nonneg _)) (by positivity)
  refine (abs_prod_bound hcoeff hsum).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ W σ ^ 6)]
  field_simp
  nlinarith only [show 0 ≤ ε^4 * γ^4 * L * W σ^6 by positivity]

end Kac

theorem scale_cube {ε a d : ℝ} (hε : 0 < ε) (g b : ℝ) :
    ε^4 * (ε^2)⁻¹ / (accel a b ε * amplitude d b ε) * rangeParam g b ε ^ 4 =
      (a*d)⁻¹ * g^4 * ε ^ (5*b-2) := by
  rw [show ε^4 * (ε^2)⁻¹ / (accel a b ε * amplitude d b ε) =
    ε * currentScale a d b ε by unfold currentScale; ring, scale_power hε,
    rangeParam, mul_pow]
  have he : ε ^ (5*b-2) = ε * ε ^ (b-3) * (ε ^ b)^4 := by
    rw [show 5*b-2 = 1 + (b-3) + b*(↑(4:ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hε, Real.rpow_add hε, Real.rpow_one, Real.rpow_mul_natCast hε.le]
  rw [he]; ring

variable {a₀ d₀ g₀ b ζ c C M L q : ℝ} {n N : ℕ}
  {k : Kac (Grid N)} {β : ℝ} {m : ℤ} {p : Grid N → ℝ}
  {W : Config (Grid N) → ℝ}

theorem CurrentInputs.transport_bound {i : Fin 2}
    (h : CurrentInputs k β m p (axes N i) g₀ b ζ c C M n W)
    (ha : 0 < a₀) (hd : 0 < d₀) (hg : 0 < g₀)
    (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hζ : 0 ≤ ζ) (hz : ζ ≤ (7*b-3)/8)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hM : 1 ≤ M) (hn : 8 ≤ ζ/2*n)
    (hk : k.TranslationInvariant) (hL : 0 < L)
    (φ : Grid N → ℝ) (hφ : ∀ x, |grad (mesh N) (axes N i) φ x| ≤ L) :
    k.resNorm β m (bonds (axes N)) (accel a₀ b (mesh N))
      (k.driftTransport β (axes N) (mesh N) (accel a₀ b (mesh N))
        (amplitude d₀ b (mesh N)) φ i) ≤
      L * (currentCoefficient a₀ d₀ g₀ (replacementConstant 2 c g₀ C) (multScale C) *
        M * mesh N ^ (lossExponent b - ζ)) := by
  let ψ := fun x => grad (mesh N) (axes N i) (k.apply φ) x / L
  have hp (x) : |ψ x| ≤ 1 := by
    unfold ψ
    rw [← k.apply_grad hk, abs_div, abs_of_pos hL, div_le_iff₀ hL, one_mul]
    exact k.apply_bounded hφ _
  have he : k.driftTransport β (axes N) (mesh N) (accel a₀ b (mesh N))
      (amplitude d₀ b (mesh N)) φ i =
      L • scaledCurrentError k β (axes N i) a₀ d₀ b true ψ := by
    ext σ
    simp only [driftTransport, Pi.smul_apply, smul_eq_mul, scaledCurrentError, ψ]
    rw [mul_left_comm L, mul_sum _ _ L]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    field_simp
  have heps := mesh_pos N
  have hα : 0 < accel a₀ b (mesh N) := by unfold accel; positivity
  rw [he, k.resNorm_smul β m _ hα, abs_of_pos hL]
  exact mul_le_mul_of_nonneg_left (h.bound ha hd hg hb hb' hζ hz hc hC hM hn true ψ hp) hL.le

def driftError (k : Kac (Grid N)) (β q a₀ d₀ b : ℝ) (φ : Grid N → ℝ) :=
  let ε := mesh N
  let α := accel a₀ b ε
  let δ := amplitude d₀ b ε
  k.generator β (bonds (axes N)) α (k.fieldTest ε δ φ) -
    k.drift0 β q (axes N) ε α δ φ

theorem drift_bound (ha : 0 < a₀) (hd : 0 < d₀) (hg : 0 < g₀)
    (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hζ : 0 ≤ ζ) (hz : ζ ≤ (7*b-3)/8)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hM : 1 ≤ M) (hn : 8 ≤ ζ/2*n)
    (h : ∀ i, CurrentInputs k β m p (axes N i) g₀ b ζ c C M n W)
    (hk : k.TranslationInvariant) (hq : ∀ x a, k.K x (x+axes N a) = q) (hL : 0 < L)
    (φ : Grid N → ℝ) (hφ : ∀ i x, |grad (mesh N) (axes N i) φ x| ≤ L)
    (hlap : ∀ x, |lap (mesh N) (axes N) φ x| ≤ L) :
    k.resNorm β m (bonds (axes N)) (accel a₀ b (mesh N))
      (driftError k β q a₀ d₀ b φ) ≤
      L * (currentCoefficient a₀ d₀ g₀ (replacementConstant 2 c g₀ C) (multScale C) *
        M * mesh N ^ (lossExponent b - ζ)) +
      (10 * (a₀*d₀)⁻¹ * g₀^4 * L * M) * mesh N ^ (5*b - 2 - ζ) := by
  have he := mesh_pos N
  have hα : 0 < accel a₀ b (mesh N) := by unfold accel; positivity
  have hδ : 0 < amplitude d₀ b (mesh N) := by unfold amplitude; positivity
  dsimp only [driftError]
  rw [k.drift_split β q _ _ _ _ he.ne' hδ.ne' hα.ne' hk hq]
  apply (k.resNorm_add β m _ hα _ _).trans
  apply add_le_add
  · rw [k.resNorm_smul β m _ hα, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have hu := fun i => (h i).transport_bound ha hd hg hb hb' hζ hz hc hC hM hn hk hL φ (hφ i)
    refine (mul_le_mul_of_nonneg_left ((k.resNorm_sum β m _ hα _ _).trans
      (sum_le_sum (fun i _ => hu i))) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · refine ((h 0).thermal.cube_bound m (axes N) hα hδ (fun x => hq x 0)
      (h 0).moment φ hlap).trans ?_
    rw [mesh_card, mul_assoc (10:ℝ) (_ / _) (_^4), scale_cube he,
      sub_eq_add_neg (5*b-2), Real.rpow_add he (5*b-2)]
    exact le_of_eq (by ring)


/-- l:drift-expansion for any sequence of grid tests with uniform bounds on
both the first differences and the discrete Laplacian. -/
theorem drift_expansion (size : ℕ → ℕ) (hsize : Tendsto size atTop atTop)
    {K : ∀ N, Kac (Grid (size N))} {B Q : ℕ → ℝ} {mu : ℕ → ℤ}
    {P : ∀ N, Grid (size N) → ℝ} {Y : ∀ N, Config (Grid (size N)) → ℝ} {φ : ∀ N, Grid (size N) → ℝ}
    (ha : 0 < a₀) (hd : 0 < d₀) (hg : 0 < g₀)
    (hb : 1/2 ≤ b) (hb' : b < 1) (hζ : 0 < ζ) (hz : ζ < (7*b-3)/8)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hM : 1 ≤ M) (hn : 8 ≤ ζ/2*n) (hL : 0 < L)
    (h : ∀ᶠ N in atTop,
      (∀ i, CurrentInputs (K N) (B N) (mu N) (P N) (axes (size N) i) g₀ b ζ c C M n (Y N)) ∧
      (K N).TranslationInvariant ∧ (∀ x a, (K N).K x (x+axes (size N) a) = Q N) ∧
      (∀ i x, |grad (mesh (size N)) (axes (size N) i) (φ N) x| ≤ L) ∧
      (∀ x, |lap (mesh (size N)) (axes (size N)) (φ N) x| ≤ L)) :
    Tendsto (fun N => (K N).resNorm (B N) (mu N) (bonds (axes (size N))) (accel a₀ b (mesh (size N)))
      (driftError (K N) (B N) (Q N) a₀ d₀ b (φ N))) atTop (𝓝 0) := by
  have h₁ := ((mesh_pow (by unfold lossExponent; linarith : 0 < lossExponent b - ζ)).const_mul
    (currentCoefficient a₀ d₀ g₀ (replacementConstant 2 c g₀ C) (multScale C) * M)).const_mul L
  have h₂ := (mesh_pow (by linarith : 0 < 5*b - 2 - ζ)).const_mul
    (10 * (a₀*d₀)⁻¹ * g₀^4 * L * M)
  have ht := h₁.add h₂
  simp only [mul_zero, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.comp hsize) ?_ ?_
  · exact Eventually.of_forall fun N => (K N).resNorm_nonneg _ _ _ _
      (by have := mesh_pos (size N); unfold accel; positivity) _
  · filter_upwards [h] with N hN
    exact drift_bound ha hd hg hb hb'.le hζ.le hz.le hc hC hM hn
      hN.1 hN.2.1 hN.2.2.1 hL _ hN.2.2.2.1 hN.2.2.2.2

end Kawasaki

