import Kawasaki.BesovSobolev
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! §2, l:negembed. Realize the Hilbert norm by multiplying Fourier
coefficients by the square root of the Sobolev weight, in ℓ²(ℤ²;ℂ).
The image of every closed Besov ball is compact for the strong norm. -/
open MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Kawasaki

abbrev FourierL2 := lp (fun _ : Frequency => ℂ) 2

def sobScaled (s : ℝ) (u : Spectrum) : Spectrum :=
  fun k => (√((1 + omega k)^s) : ℂ) * u k

theorem sobScaled_sq (s : ℝ) (u : Spectrum) (k : Frequency) :
    ‖sobScaled s u k‖^2 = sobTerm s u k := by
  have h := omega_weight_pos k
  rw [sobScaled, norm_mul, mul_pow, Complex.norm_real,Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), sobTerm]

theorem sobScaled_injective (s : ℝ) : Function.Injective (sobScaled s) := by
  intro u v he
  funext k
  have h := omega_weight_pos k
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity : √((1+omega k)^s) ≠ 0)) (congrFun he k)

theorem sobScaled_sub (s : ℝ) (u v : Spectrum) :
    sobScaled s (u-v) = sobScaled s u - sobScaled s v := by
  ext k; simp only [sobScaled, Pi.sub_apply, mul_sub]

theorem sobScaled_norm {s : ℝ} {u : Spectrum} {z : FourierL2}
    (hz : (z : Spectrum) = sobScaled s u) :
    ‖z‖^2 = ∑' k, sobTerm s u k := by
  have ht := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z
  simpa only [hz,ENNReal.toReal_ofNat,Real.rpow_two,sobScaled_sq] using ht

variable {ρ : Plane → ℝ} {s t a : ℝ} (h : Cutoff ρ)

def intoSob (hst : s < t) (v : Little h t) : FourierL2 :=
  ⟨sobScaled s (coeff h t v),memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,sobScaled_sq] using
      ((little_bound h t v).sobolev h hst).1)⟩

theorem intoSob_lipschitz (hst : s < t) (v w : Little h t) :
    ‖intoSob h hst v - intoSob h hst w‖ ≤ √(sobCost s t)*‖v-w‖ := by
  have he : ((intoSob h hst v - intoSob h hst w : FourierL2) : Spectrum) =
      sobScaled s (coeff h t (v-w)) := by rw [coeff_sub,sobScaled_sub]; rfl
  apply le_of_sq_le_sq _ (by positivity)
  rw [sobScaled_norm he, mul_pow,Real.sq_sqrt (sobCost_nonneg _ _)]
  exact ((little_bound h t (v-w)).sobolev h hst).2

theorem intoSob_cont (hst : s < t) : Continuous (intoSob h hst) := by
  apply LipschitzWith.continuous (K := ⟨√(sobCost s t),by positivity⟩)
  exact lipschitzWith_iff_norm_sub_le.mpr (intoSob_lipschitz h hst)

include h in
theorem sobolev_compact_embedding (hsa : s < a) (M : ℝ) :
    IsCompact {z : FourierL2 | ∃ u : Spectrum,
      BesovBound ρ a u M ∧ (z : Spectrum) = sobScaled s u} := by
  obtain ⟨t,hst,hta⟩ := exists_between hsa
  have he : {z : FourierL2 | ∃ u : Spectrum,
        BesovBound ρ a u M ∧ (z : Spectrum) = sobScaled s u} =
      intoSob h hst '' {v : Little h t | BesovBound ρ a (coeff h t v) M} := by
    ext z
    constructor
    · rintro ⟨u,hu,hz⟩
      obtain ⟨v,hv⟩ := weaker_mem h hta hu
      refine ⟨v,by simpa only [Set.mem_setOf_eq,hv] using hu,lp.ext ?_⟩
      rw [hz,← hv]
      rfl
    · rintro ⟨v,hv,rfl⟩
      exact ⟨coeff h t v,hv,rfl⟩
  rw [he]
  exact (compact_embedding h hta M).image (intoSob_cont h hst)

end Kawasaki
