import Kawasaki.RefreshTail
import Kawasaki.BlockBounds

/-! The variance of each dyadic block is bounded independently of its
frequency, the terminal point and the number of auxiliary steps. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}
variable {u : Spectrum} {m : ℤ} {n : ℕ}

variable {ρ : Plane → ℝ} {c : ℂ} {j : ℕ}
def multiplier (ρ : Plane → ℝ) (j : ℕ) (c : ℂ) (v : Torus) (i : Frequency) :=
  c * ((band ρ j i:ℂ)*charT i v)

def piece (ρ : Plane → ℝ) (j : ℕ) (δ : ℝ) (z : Grid N → ℝ) :=
  block ρ j (fourierT (extension (fun x => ((z x / δ:ℝ) : ℂ))))

theorem piece_support (H : Cutoff ρ) (j : ℕ) (δ : ℝ) (z : Grid N → ℝ) :
    covers (freqBox (2^(j+1))) (fourierT (piece ρ j δ z)) := by
  intro i hi
  rw [piece,H.block_coeff,not_ne_iff.mp (mt H.band_mem hi),Complex.ofReal_zero,zero_mul]

theorem mult_bound (H : Cutoff ρ) (hc : ‖c‖ ≤ 1) (v : Torus) (i : Frequency) :
    ‖multiplier ρ j c v i‖ ≤ 1 := by
  rw [multiplier,norm_mul,norm_mul,charT_abs,mul_one,Complex.norm_real,norm_eq_abs,
    abs_of_nonneg (H.band_nonneg _ _)]
  exact mul_le_one₀ hc (H.band_nonneg _ _) (H.band_le_one _ _)

theorem test_mult (H : Cutoff ρ) (c : ℂ) (v : Torus) (z : Grid N → ℝ) (δ : ℝ) :
    test δ (multiplier ρ j c v) z = (c * piece ρ j δ z v).re := by
  rw [test,piece,H.block_on (extension_covers _) _,trigSum_eval,mul_sum,Complex.re_sum,
    Complex.re_sum,sum_div]
  apply sum_congr rfl
  intro i hi
  rw [extension_coeff,if_pos hi]
  have ht : dft (fun x => ((z x / δ:ℝ):ℂ)) (index N i) = (δ⁻¹:ℂ) * hat z i := by
    simpa only [div_eq_inv_mul,Complex.ofReal_inv,Complex.ofReal_mul,hat] using
      hat_scale δ⁻¹ z i
  rw [ht,multiplier,show c * ((band ρ j i * ((δ⁻¹:ℂ) * hat z i)) * charT i v) =
    (c*((band ρ j i:ℂ)*charT i v)*hat z i) * ((δ:ℂ)⁻¹) by ring,
    ← Complex.ofReal_inv,div_eq_mul_inv]
  conv_rhs => rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem variance_mult (H : Cutoff ρ) (hc : ‖c‖ ≤ 1) (hV : 0 ≤ V)
    (hv : ∀ i ∈ freqBox N, 0 ≤ K.auxVariance Q β i ∧
      K.auxVariance Q β i ≤ V/(1+freqLen i)^2)
    (v : Torus) (j : ℕ) : variance K Q β (multiplier ρ j c v) ≤ 100*V := by
  let B := (2:ℝ)^j
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hb : 0 < B := zero_lt_one.trans_le hB
  let u := multiplier ρ j c v
  have he (i : Frequency) (hi : i ∈ freqBox N) :
      ‖u i‖^2*K.auxVariance Q β i ≤
        if i ∈ freqBox (2^(j+1)) then 4*V/B^2 else 0 := by
    by_cases he' : band ρ j i = 0
    · simp only [u,multiplier,he',Complex.ofReal_zero,zero_mul,mul_zero,norm_zero]
      split <;> simp
      positivity
    rw [if_pos (H.band_mem he')]
    apply (mul_le_of_le_one_left (hv i hi).1 (pow_le_one₀ (norm_nonneg _) (mult_bound H hc v i))).trans
    apply (hv i hi).2.trans
    have hi' := H.band_scale he'
    have h0 := freqLen_nonneg i
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hi' 2) hV).trans
    exact le_of_eq (by ring)
  apply (sum_le_sum he).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have ht : (freqBox N).filter (fun i => i ∈ freqBox (2^(j+1))) ⊆ freqBox (2^(j+1)) :=
    fun i hi => (mem_filter.mp hi).2
  have hs : (((freqBox N).filter (fun i => i ∈ freqBox (2^(j+1)))).card:ℝ) ≤ (5*B)^2 := by
    apply (Nat.cast_le.mpr (card_le_card ht)).trans
    rw [card_freqBox]
    push_cast
    rw [pow_succ _ j]
    exact pow_le_pow_left₀ (by positivity) (by unfold B at *; linarith) _
  apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 4*V/B^2)).trans
  exact le_of_eq (by field_simp; ring)

end Kawasaki.Refresh
