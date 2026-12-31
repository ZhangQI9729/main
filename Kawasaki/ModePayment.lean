import Kawasaki.BandDerivative

/-! Frequency-by-frequency damping, using the centered response
at frequency zero. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
open Refresh (hat hat_zero hat_add hat_scale hat_inv hat_sq hat_apply)
open scoped ComplexConjugate
variable {L : ℝ}

theorem hat_velocity (hk : K.TranslationInvariant) (β θ Q δ : ℝ)
    (σ : Config (Grid N)) (y : Grid N → ℝ) (i : Frequency) :
    hat (velocity K β θ Q δ σ y) i =
      (K.symbol (index N i):ℂ)*hat (force K β θ Q δ σ) i -
      (K.auxDecay Q θ i:ℂ)*hat y i := by
  have ht : velocity K β θ Q δ σ y = fun x =>
      Q * (θ*K.apply y x + (-1)*y x) + K.apply (force K β θ Q δ σ) x := by
    funext x; simp [velocity,relax,sub_eq_add_neg]
  rw [ht,hat_add,hat_scale,hat_add,hat_scale,hat_scale,hat_apply hk,hat_apply hk,Kac.auxDecay]
  push_cast; ring

theorem mode_damping {a l R B : ℝ} (hr : 0 < R) (ha : R ≤ a) (hl : |l| ≤ R*B) (x z : ℂ) :
    modeWork x ((l:ℂ)*z - (a:ℂ)*x) ≤ R * (B^2 * ‖z‖^2 - ‖x‖^2) := by
  have he : modeWork x ((l:ℂ)*z - (a:ℂ)*x) =
      2*(((l:ℂ)*z*conj x).re - a*‖x‖^2) := by
    rw [modeWork,sub_mul,mul_assoc (a:ℂ),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re]
  have hx := Complex.re_le_norm ((l:ℂ)*z*conj x)
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs] at hx
  rw [he]
  linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (norm_nonneg z)) (norm_nonneg x),
    mul_nonneg hr.le (sq_nonneg (B*‖z‖-‖x‖))]

theorem Scale.band_damping (a : Scale K β 1 Q δ m c B) (hs : Smoothing K Q L)
    (hL : 0 < L) (H : Cutoff ρ) (hj : j ∈ gridLevels N) (σ : Config (Grid N))
    (hy : ∑ i, y i = 0) :
    bandWork ρ j y (velocity K β 1 Q δ σ y) ≤
      bandRate Q c j * (bandFactor L B c j^2 * bandSq ρ j (force K β 1 Q δ σ) -
        bandSq ρ j y) := by
  have hr := bandRate_pos a.hQ a.pos j
  let R := bandRate Q c j
  let A := bandFactor L B c j
  let z := force K β 1 Q δ σ
  have ht (i) (hi : i ∈ freqBox N) (he : gridBand ρ N j i ≠ 0) :
      modeWork (hat y i) (hat (velocity K β 1 Q δ σ y) i) ≤
      R * (A^2 * ‖hat z i‖^2 - ‖hat y i‖^2) := by
    by_cases hi' : i = 0
    · rw [hi',hat_zero hy]
      simp only [modeWork,map_zero,mul_zero,Complex.zero_re,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow,sub_zero]
      exact mul_nonneg hr.le (by positivity)
    obtain ⟨hd,hl⟩ := a.band_estimates hs hL H hj (mem_freqBox.mp hi) hi' he
    rw [hat_velocity a.invariant]
    exact mode_damping hr hd hl _ _
  rw [bandWork,bandSq,bandSq,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  by_cases he : gridBand ρ N j i = 0
  · simp [he]
  apply (mul_le_mul_of_nonneg_left (ht i hi he) (sq_nonneg _)).trans
  unfold R A z
  exact le_of_eq (by ring)

end Kawasaki.Auxiliary
