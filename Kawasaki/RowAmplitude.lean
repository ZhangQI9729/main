import Kawasaki.TerminalHermite

/-! The point and smooth rows stay in the spectral unit ball under the backward flow. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {B D r a : ℝ} {u v : Grid N → ℝ}

variable {ρ : Plane → ℝ}

theorem terminal_band (H : Cutoff ρ) (x : Grid N)
    (hu : u = pointRow x ∨ ∃ J : ℝ, 1 ≤ J ∧ u = cutRow ρ J x) :
    centerVec u ∈ bandBox N := by
  refine ⟨centerVec_sum _,fun i hi => ?_⟩
  by_cases hi' : i = 0
  · rw [hi',intensity_zero (centerVec_sum _)]; exact zero_le_one
  have hn : index N i ≠ 0 := fun he => hi' (index_injective (mem_freqBox.mp hi)
    (by simp [InBox]) (by simpa [index] using he))
  have he : symbol (centerVec u) (index N i) = symbol u (index N i) := by
    simp only [symbol,centerVec,Complex.ofReal_sub,sub_mul,sum_sub_distrib,← mul_sum,mode_sum,
      if_neg hn,mul_zero,sub_zero]
  rw [Chaos.intensity,he]
  rcases hu with rfl|⟨J,_,rfl⟩
  · simp [symbol,pointRow,apply_ite Complex.ofReal]
  rw [symbol_cutRow H,norm_mul,mode_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact pow_le_one₀ (H.nonneg _) (H.cut_le_one _ _)

theorem advance_band (hk : K.TranslationInvariant) (ha : Stable K Q θ)
    (hu : u ∈ bandBox N) (ht : 0 ≤ t) : advance K Q θ u t ∈ bandBox N := by
  refine ⟨advance_center _ _ _ _ _,fun i hi => ?_⟩
  by_cases hi' : i = 0
  · rw [hi',intensity_zero (advance_center _ _ _ _ _)]; exact zero_le_one
  have hd (s : ℝ) := transfer_slope (advance_deriv hk Q θ u s)
    (intensity_diff (index N i) _) (intensity_deriv hk Q θ _ i)
  have hm := antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt) (fun s => by
    rw [(hd s).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (mul_nonneg (ha _ hi hi').le (intensity_nonneg _ _)))
  have he := hm ht
  simp only [Function.comp_apply,advance_zero _ _ _ hu.1] at he
  exact he.trans (hu.2 i hi)

variable (k : Scale K β θ Q δ m c B)
include k

theorem Scale.row_amplitude (Ω : Type) (hu : centerVec u ∈ bandBox N) (T : ℝ) :
    MarkBound (rowMark Ω K Q θ δ u T) (4*(B*δ)) :=
  spinMark_bound fun t _ x => k.loading_bound
    (advance_band k.invariant k.stable hu (sub_nonneg.mpr (min_le_right t T))) x

theorem Scale.row_variance (hu : centerVec u ∈ bandBox N) (T : ℝ) :
    prediction K Q θ u T T ≤ B*width N := by
  rw [prediction_end k.invariant k.stable,← covariance_center]
  exact (band_covariance k.stable hu).trans k.trace

end Kawasaki.Auxiliary

