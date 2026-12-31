import Kawasaki.LogPeak
import Kawasaki.PowerNorm

/-! §3 l:supZ. The constants below are uniform over the grid and
the origin of the time interval for fixed spectral trace constant T. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)} {Y : ℝ → Ω → Grid N → ℝ}
    {hm : |m| ≤ (Fintype.card (Grid N) : ℤ)}
    {hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]} {hQ : 0 ≤ Q}

theorem lower_lp {E : Type} [NormedAddCommGroup E] {U : Ω → E} {p : ℕ} {q : ℝ}
    (hu : AllLp μ U) (hc : 0 ≤ C) (hr : 0 < q) (hp : q ≤ p)
    (hb : (∫ w, ‖U w‖^p ∂μ) ≤ C^p) : lpNorm U (ENNReal.ofReal q) μ ≤ C := by
  have hp' : 0 < p := by exact_mod_cast (hr.trans_le hp)
  have hl : lpNorm U p μ ≤ C := by
    apply le_of_pow_le_pow_left₀ hp'.ne' hc
    rw [hu.power_norm hp']
    exact hb
  have he := hu.lower_exponent hr hp hl
  rw [← hu.real_norm hr] at he
  exact (Real.rpow_le_rpow_iff lpNorm_nonneg hc hr).mp he

def widthConstant (T : ℝ) (p : ℕ) := logMoment T p ^ ((p:ℝ)⁻¹)

theorem widthConstant_pos (hT : 0 ≤ T) (p : ℕ) : 0 < widthConstant T p :=
  rpow_pos_of_pos (logMoment_pos hT _) _

theorem width_power (hT : 0 ≤ T) (N : ℕ) {p : ℕ} (hp : 0 < p) :
    (widthConstant T p * width N)^p = logMoment T p * width N^p := by
  rw [mul_pow,widthConstant,rpow_inv_natCast_pow (logMoment_pos hT _).le hp.ne']

variable (h : Chain (K.auxStationary β hQ m hm hp) μ X)
    (hm' : |(m:ℝ)/Fintype.card (Grid N)| ≤ 1/2) (hβ : |β| ≤ 2)
    (hd : 0 < δ) (hq : Q = Fintype.card (Grid N)*δ^2)
    (hk : K.TranslationInvariant) (ha : Stable K Q θ)
    (hl : ∑ k, |K.symbol k| ≤ Fintype.card (Grid N)*δ/4)
    (hT : 0 ≤ T) (hv : ∑ i ∈ freqBox N, K.auxVariance Q θ i ≤ T*width N)
    (ht : |θ| ≤ 2) (hd' : δ ≤ 1)
include h hm' hβ hd hq hk ha hl hT hv ht hd'

theorem noise_moments (a : ℝ) :
    AllLp μ (maxNoise K β θ Q δ X a) ∧ ∀ p : ℕ,
      (∫ w, ‖maxNoise K β θ Q δ X a w‖^p ∂μ) ≤ logMoment T p*width N^p := by
  let Y := remainder K β θ Q δ X
  have hy : Driven h Y (velocity K β θ Q δ) := driven h hk ha (by linarith) δ
  have hreg := magnitude_regular hy a (a+1)
  have hab : a ≤ a+1 := by linarith
  have hM : Measurable (maxNoise K β θ Q δ X a) :=
    hreg.measurable hab fun r _ => (magnitude_adapted hy r).mono (h.past.le _) le_rfl
  have hp : ∀ w, 0 ≤ maxNoise K β θ Q δ X a w := hreg.nonneg hab
  obtain ⟨hi,he⟩ := noise_peak (h := h) hm' hβ hd hq hk ha hl hv ht hd' a
  have hh (p : ℕ) := log_bound hT hp hM hi he p
  have hx : (fun w => ‖maxNoise K β θ Q δ X a w‖) = maxNoise K β θ Q δ X a :=
    funext fun w => (Real.norm_eq_abs _).trans (abs_of_nonneg (hp w))
  rw [← hx] at hh
  exact ⟨AllLp.of_pow hM.aestronglyMeasurable (fun j => (hh j).1),fun p => (hh p).2⟩

theorem supZ (a : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    lpNorm (maxNoise K β θ Q δ X a) (ENNReal.ofReal p) μ ≤
      widthConstant T ⌈p⌉₊ * width N := by
  obtain ⟨he,hb⟩ := noise_moments h hm' hβ hd hq hk ha hl hT hv ht hd' a
  have hp' := zero_lt_one.trans_le hp
  apply lower_lp he (mul_nonneg (widthConstant_pos hT _).le (zero_le_one.trans (width_one N)))
    hp' (Nat.le_ceil p)
  rw [width_power hT N (Nat.ceil_pos.mpr hp')]
  exact hb _

end Kawasaki.Auxiliary
