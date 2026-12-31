import Kawasaki.TorusSeries
import Kawasaki.BesovCompact

/-! §2, e:cminusH. Every finite set of torus frequencies embeds in a
large enough grid without touching the upper edge. This transfers the
uniform partition estimate. No interchange of conditionally convergent
Fourier series is needed. -/
open Finset Real MeasureTheory
noncomputable section
namespace Kawasaki

def torusL2Sq (f : C(Torus,ℂ)) := ∫ v, ‖f v‖^2 ∂haarTorus
def sobTerm (s : ℝ) (u : Spectrum) (k : Frequency) := (1+omega k)^s * ‖u k‖^2
def blockTerm (ρ : Plane → ℝ) (s : ℝ) (u : Spectrum) (j : ℕ) :=
  dyadicWeight (2*s) j * torusL2Sq (block ρ j u)

theorem torusL2Sq_le (f : C(Torus,ℂ)) : torusL2Sq f ≤ ‖f‖^2 := by
  have hi : Integrable (fun v => ‖f v‖^2) haarTorus :=
    (show Continuous _ by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht := integral_mono hi (integrable_const (‖f‖^2)) (fun v =>
    pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm v) 2)
  simpa only [torusL2Sq,integral_const,probReal_univ,one_smul] using ht

theorem sobTerm_nonneg (s : ℝ) (u : Spectrum) (k : Frequency) : 0 ≤ sobTerm s u k :=
  mul_nonneg (Real.rpow_nonneg (omega_weight_pos k).le _) (sq_nonneg _)

theorem blockTerm_nonneg (ρ : Plane → ℝ) (s : ℝ) (u : Spectrum) (j : ℕ) :
    0 ≤ blockTerm ρ s u j :=
  mul_nonneg (weight_pos _ _).le (integral_nonneg fun _ => sq_nonneg _)

theorem grid_contains (S : Finset Frequency) : ∃ N : ℕ, ∀ k ∈ S, k ∈ freqBox N ∧
    freqLen k ≤ (2:ℝ)^gridTop N := by
  let J := S.sup modeLevel
  let N := 32*2^J
  have hj : J ≤ gridTop N := Nat.le_log_of_pow_le (by decide) (by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 32)]
    unfold N; omega)
  refine ⟨N, fun k hk => ?_⟩
  have h1 := (modeLevel_covers k).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_sup (f := modeLevel) hk))
  exact ⟨mem_freqBox.mpr (inBox_of_freqLen (h1.trans (by
    exact_mod_cast (show 2^J ≤ N by unfold N; omega)))),
    h1.trans (pow_le_pow_right₀ (by norm_num) hj)⟩

variable {ρ : Plane → ℝ} {s t M : ℝ} {u : Spectrum}

theorem Cutoff.sob_finite (h : Cutoff ρ) (s : ℝ) (u : Spectrum)
    (hs : Summable (blockTerm ρ s u)) (S : Finset Frequency) :
    ∑ k ∈ S, sobTerm s u k ≤ 2*sobConstant^|s| * ∑' j, blockTerm ρ s u j := by
  obtain ⟨N,hN⟩ := grid_contains S
  let b (j : ℕ) (k : Frequency) := dyadicWeight (2*s) j * ‖fourierT (block ρ j u) k‖^2
  have ht (k) (hk : k ∈ S) :
      sobTerm s u k ≤ 2*sobConstant^|s| * ∑ j ∈ gridLevels N, b j k := by
    obtain ⟨hkm,hk'⟩ := hN k hk
    apply (mul_le_mul_of_nonneg_right (h.grid_weight_sum hkm s).1 (sq_nonneg (‖u k‖))).trans
    rw [mul_assoc, sum_mul]
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have he : gridBand ρ N j k = band ρ j k := by
      rcases gridLevel_cases hj with hl|rfl
      · rw [gridBand,if_pos hl]
      rw [gridBand_last, Pi.sub_apply, h.one (by positivity) hk', h.band_lower hk',sub_self]
    rw [he]
    unfold b
    rw [h.block_coeff,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_assoc]
  apply (sum_le_sum ht).trans
  rw [← mul_sum,sum_comm]
  have hc := sobConstant_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (hs.sum_le_tsum (gridLevels N) (fun _ _ => blockTerm_nonneg _ _ _ _))
  refine sum_le_sum fun j _ => ?_
  unfold b blockTerm torusL2Sq
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ _).le
  exact ((parseval_torus _).summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq
    (parseval_torus _).tsum_eq

theorem Cutoff.sob_estimate (h : Cutoff ρ) (hs : Summable (blockTerm ρ s u)) :
    Summable (sobTerm s u) ∧
      ∑' k, sobTerm s u k ≤ 2*sobConstant^|s| * ∑' j, blockTerm ρ s u j := by
  have ht := h.sob_finite s u hs
  exact ⟨summable_of_sum_le (sobTerm_nonneg _ _) ht, Real.tsum_le_of_sum_le (sobTerm_nonneg _ _) ht⟩

end Kawasaki
