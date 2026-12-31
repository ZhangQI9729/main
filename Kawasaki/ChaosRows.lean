import Kawasaki.PairedEstimate
import Kawasaki.RefreshBlock

/-! The symbol of a real row is the Hermitian part of its prescribed
complex Fourier coefficients. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Chaos
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}

theorem symbol_row (u : Spectrum) (t : Grid N) :
    2 * symbol (Refresh.row N 1 u) t = u (centered t) + conj (u (-centered t)) := by
  let U := fun x : Grid N => u (centered x)
  have h (x : Grid N) : 2 * (↑(Refresh.row N 1 u x):ℂ) =
      dft U x + conj (dft U x) := by
    simp only [Refresh.row,div_one,U]
    apply Complex.ext <;> simp
    ring
  have ht : ∑ x, conj (dft U x) * mode x t = conj (U (-t)) := by
    conv_rhs => rw [← dft_inversion U (-t),map_sum]
    simp only [map_mul,mode_neg,starRingEnd_self_apply]
  rw [symbol,mul_sum]
  simp_rw [← mul_assoc,h,mode_symm t,add_mul,sum_add_distrib,dft_inversion,ht]
  simp [U]

theorem row_intensity {u : Spectrum} (hu : ∀ k, ‖u k‖ ≤ 1) (t : Grid N) :
    intensity (Refresh.row N 1 u) t ≤ 1 := by
  have ht := norm_add_le (u (centered t)) (conj (u (-centered t)))
  rw [← symbol_row u t,norm_mul,Complex.norm_ofNat,Complex.norm_conj] at ht
  exact pow_le_one₀ (norm_nonneg _) (by linarith [hu (centered t),hu (-centered t)])

theorem row_sum {u : Spectrum} (hu : ∀ k, ‖u k‖ ≤ 1) (hv : covers (freqBox J) u) :
    ∑ t, intensity (Refresh.row N 1 u) t ≤ (2*(J:ℝ)+1)^2 := by
  have hn (t : Grid N) (ht : centered t ∉ freqBox J) :
      intensity (Refresh.row N 1 u) t = 0 := by
    have he := symbol_row u t
    rw [hv _ ht,hv _ (by simpa using ht),map_zero,add_zero] at he
    rw [intensity,(mul_eq_zero.mp he).resolve_left (by norm_num),norm_zero,zero_pow (by decide)]
  apply le_trans (b := ∑ t : Grid N, if centered t ∈ freqBox J then (1:ℝ) else 0)
  · apply sum_le_sum
    intro t _
    split
    · exact row_intensity hu _
    · exact (hn _ ‹_›).le
  rw [sum_centered N (fun i => if i ∈ freqBox J then (1:ℝ) else 0),
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hh := card_le_card (show (freqBox N).filter (· ∈ freqBox J) ⊆ freqBox J from
    fun _ h => (mem_filter.mp h).2)
  rw [card_freqBox] at hh
  exact_mod_cast hh

def row (N : ℕ) (ρ : Plane → ℝ) (j : ℕ) (c : ℂ) (v : Torus) :=
  Refresh.row N 1 (Refresh.multiplier ρ j c v)

theorem row_eval (H : Cutoff ρ) (c : ℂ) (v : Torus) (f : Grid N → ℝ) :
    evaluate (row N ρ j c v) f =
      (c * block ρ j (fourierT (extension (fun x => (f x:ℂ)))) v).re := by
  have he := Refresh.test_mult H (j := j) c v f 1
  rw [Refresh.test_row] at he
  simp only [Refresh.piece,div_one] at he
  rw [← he,evaluate,row]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem row_budget (H : Cutoff ρ) {c : ℂ} (hc : ‖c‖ ≤ 1) (v : Torus) (N j : ℕ) :
    ∑ t, intensity (row N ρ j c v) t ≤ 25*dyadicWeight 2 j := by
  apply (row_sum (Refresh.mult_bound H hc v)
    (J := 2^(j+1)) (N := N) (fun k hk => by
      simp [Refresh.multiplier,not_ne_iff.mp (mt H.band_mem hk)])).trans
  rw [weight_rpow,Real.rpow_two,show (25:ℝ) = 5^2 by norm_num,← mul_pow]
  push_cast
  rw [pow_succ (2:ℝ) j]
  gcongr
  linarith [one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2)]

end Kawasaki.Chaos
