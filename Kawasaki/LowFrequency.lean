import Kawasaki.KacExpansion
import Kawasaki.RenormalizedDrift

/-! Deduce the exact low-frequency input of the drift theorem from the
isotropy, support, and second-moment limit of the sampled interaction. -/
open Filter Real
open scoped Topology
noncomputable section
namespace Kawasaki

theorem range_limit {ε : ℕ → ℝ} {b : ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hp : ∀ n, 0 < ε n) (hb : b < 1) (g : ℝ) :
    Tendsto (fun n => physRange g b (ε n)) atTop (𝓝 0) := by
  have h := (he.rpow_const (Or.inr (sub_pos.mpr hb).le)).const_mul g⁻¹
  rw [Real.zero_rpow (sub_pos.mpr hb).ne', mul_zero] at h
  exact h.congr' (Eventually.of_forall fun n => (phys_power (hp n) g b).symm)

theorem Kac.scaled_expansion {N : ℕ} (K : Kac (Grid N)) {a g R : ℝ} (b : ℝ)
    (ha : 0 < a) (hg : 0 < g) (h : K.Isotropic)
    (hs : K.Supported (rangeParam g b (mesh N)) R) (i : Frequency) :
    let ε := mesh N
    |spectralGap ε (accel a b ε) (K.symbol (index N i)) -
      K.secondMoment (rangeParam g b ε) / (4*a*g^2) * omega i| ≤
      (omega i * R^2)^2 / (48*a*g^2) * physRange g b ε ^ 2 := by
  let ε := mesh N
  let γ := rangeParam g b ε
  let T := ε^2/(2*accel a b ε)
  let ell := physRange g b ε
  have he : 0 < ε := mesh_pos N
  have hγ : 0 < γ := by unfold γ rangeParam; positivity
  have ht : 0 < T := by unfold T accel; positivity
  have heq : T * ell^2 = 1/(2*a*g^2) := range_balance he _ _ _
  have h1 : T * (K.secondMoment γ / 2 * ell^2 * omega i) =
      K.secondMoment γ / (4*a*g^2) * omega i := by
    rw [show T * (K.secondMoment γ / 2 * ell^2 * omega i) =
      (T*ell^2)*(K.secondMoment γ / 2 * omega i) by ring, heq]
    ring
  have h2 : T * (ell^4 * (omega i * R^2)^2 / 24) =
      (omega i * R^2)^2 / (48*a*g^2) * ell^2 := by
    rw [show T * (ell^4 * (omega i * R^2)^2 / 24) =
      (T*ell^2)*(ell^2*(omega i * R^2)^2/24) by ring, heq]
    ring
  change |T * (1 - K.symbol (index N i)) - K.secondMoment γ / (4*a*g^2) * omega i| ≤
    (omega i*R^2)^2 / (48*a*g^2) * ell ^ 2
  rw [← h1, ← h2, ← mul_sub, abs_mul, abs_of_pos ht]
  exact mul_le_mul_of_nonneg_left (K.symbol_expansion γ h hγ.ne' hs i) ht.le

theorem low_frequency {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    {a g b R m₂ : ℝ} (hn : Tendsto size atTop atTop) (ha : 0 < a)
    (hg : 0 < g) (hb : b < 1)
    (hs : ∀ᶠ n in atTop, (K n).Isotropic ∧
      (K n).Supported (rangeParam g b (mesh (size n))) R)
    (hm : Tendsto (fun n => (K n).secondMoment (rangeParam g b (mesh (size n))))
      atTop (𝓝 m₂)) (s : Finset Frequency) :
    LowFrequency size K a b (m₂ / (4*a*g^2)) s := by
  intro i _
  let e (n : ℕ) := spectralGap (mesh (size n)) (accel a b (mesh (size n)))
    ((K n).symbol (index (size n) i))
  let v (n : ℕ) := (K n).secondMoment (rangeParam g b (mesh (size n))) / (4*a*g^2) * omega i
  have he := range_limit (mesh_tendsto.comp hn) (fun _ => mesh_pos _) hb g
  have ht := (he.pow 2).const_mul ((omega i * R^2)^2 / (48*a*g^2))
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
  have hdiff : Tendsto (fun n => e n - v n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
    filter_upwards [hs] with n h
    exact (K n).scaled_expansion b ha hg h.1 h.2 i
  have hv : Tendsto v atTop (𝓝 (m₂/(4*a*g^2)*omega i)) :=
    (hm.div_const _).mul_const _
  simpa only [zero_add, sub_add_cancel] using hdiff.add hv

end Kawasaki

