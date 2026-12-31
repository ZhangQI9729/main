import Kawasaki.RefreshSampling
import Kawasaki.ExtGrid
import Kawasaki.ProductWeights

/-! Uniform negative Besov moments from dyadic sampling. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}
variable {u : Spectrum} {m : ℤ} {n : ℕ}
variable {ρ : Plane → ℝ} {c : ℂ} {j p J : ℕ} {s : ℝ}

def fieldCost (s V : ℝ) (p J : ℕ) :=
  supCost V p J * ∑' j, dyadicWeight (-s*p+2) j

theorem fieldCost_pos (V : ℝ) (J : ℕ) (hp : 2 < s*p) : 0 < fieldCost s V p J :=
  mul_pos (supCost_pos _ _ _) (weight_tsum_pos (by linarith))

theorem little_sum (H : Cutoff ρ) (s δ : ℝ) (z : Grid N → ℝ) (p : ℕ) :
    ‖extendField H (-s) (fun x => z x / δ)‖^p ≤
      ∑ j ∈ range (gridTop N+7), dyadicWeight (-s) j ^ p * ‖piece ρ j δ z‖^p := by
  let B j := dyadicWeight (-s) j * ‖piece ρ j δ z‖
  obtain ⟨i,hi,hu⟩ := exists_max_image (range (gridTop N+7)) B (by
    exact ⟨0,mem_range.mpr (by omega)⟩)
  have hb : 0 ≤ B i := mul_nonneg (weight_pos _ _).le (norm_nonneg _)
  have ht : ‖extendField H (-s) (fun x => z x / δ)‖ ≤ B i := by
    apply (little_norm_le H (-s) hb).mpr
    intro j
    rw [extendField,coeff_finite H _ (extension_covers _)]
    rcases le_or_gt j (gridTop N+6) with hj|hj
    · exact hu j (mem_range.mpr (by omega))
    rw [H.block_above_grid hj,norm_zero,mul_zero]
    exact hb
  apply (pow_le_pow_left₀ (norm_nonneg _) ht p).trans
  unfold B
  rw [mul_pow]
  exact single_le_sum (f := fun j => dyadicWeight (-s) j ^ p * ‖piece ρ j δ z‖^p)
    (fun _ _ => mul_nonneg (pow_nonneg (weight_pos _ _).le _) (by positivity)) hi

namespace Gap
variable (h : Gap K β t l) (hs : Scheme K β t m)
    (hd : 0 < δ) (hQ : Q = Fintype.card (Grid N)*δ^2)
    (hL : ∑ k, |K.symbol k| ≤ Fintype.card (Grid N)*δ/4)
    (H : Cutoff ρ) (hV : 0 ≤ V)
    (hv : ∀ i ∈ freqBox N, 0 ≤ K.auxVariance Q β i ∧
      K.auxVariance Q β i ≤ V/(1+freqLen i)^2)
include h hs hd hQ hL H hV hv

theorem besov (hJ : SamplingAt J) (hp : 0 < p) (hsp : 2 < s*p) (n : ℕ) :
    avg K β t m n (fun _ z => ‖extendField H (-s) (fun x => z x / δ)‖^p) ≤
      fieldCost s V p J := by
  apply le_trans (hs.mono (G := fun _ z =>
    ∑ j ∈ range (gridTop N+7), dyadicWeight (-s) j ^ p * ‖piece ρ j δ z‖^p)
    (fun _ z _ _ => little_sum H s δ z p))
  rw [avg_sum,fieldCost]
  have he := (weight_summable (show -s*p+2 < 0 by linarith)).sum_le_tsum
    (range (gridTop N+7)) (fun _ _ => (weight_pos _ _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left he (supCost_pos _ _ _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [avg_mul]
  apply (mul_le_mul_of_nonneg_left (h.piece_moment hs hd hQ hL H hV hv hJ hp j n)
    (pow_nonneg (weight_pos _ _).le p)).trans
  rw [weight_add,← weight_power,rpow_natCast]
  exact le_of_eq (by ring)
end Gap
end Kawasaki.Refresh
