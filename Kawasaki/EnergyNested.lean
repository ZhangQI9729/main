import Kawasaki.EnergyQuadrature
import Kawasaki.TorusLp

/-! A bound at all lower cutoffs from a single high-frequency bound. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}

theorem low_fourier (H : Cutoff ρ) (hJ : 0 < J) (p : Phase) :
    fourierT (low ρ J p) = cutSpectrum ρ J (spectrum 0 p) := by
  funext k
  rw [low,lowPass,fourierT_sum]
  split
  · rfl
  · rename_i hk
    exact (H.cut_covers (by positivity : 0 < (J:ℝ)) _ _ hk).symm

theorem low_nested (H : Cutoff ρ) (hJ : 0 < J) (hn : 2*J ≤ n) (p : Phase) :
    lowPass ρ J (transform (low ρ n p)) = low ρ J p := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  change lowPass ρ J (fourierT (low ρ n p)) = _
  rw [low_fourier H (by omega) p,low,lowPass,lowPass]
  congr 1
  funext k
  have h : 2*(J:ℝ) ≤ n := by exact_mod_cast hn
  rcases le_total (freqLen k) n with hk|hk
  · simp only [cutSpectrum,H.one hn' hk,Complex.ofReal_one,one_mul]
  simp only [cutSpectrum,H.zero (by positivity : 0 < (J:ℝ)) (h.trans hk),
    Complex.ofReal_zero,zero_mul]

theorem fourth_nested (H : Cutoff ρ) (hJ : 0 < J) (hn : 2*J ≤ n) (p : Phase) :
    fourthAt ρ J p ≤ H.smoothC^4 * fourthAt ρ n p := by
  have hm : MemLp (⇑(low ρ n p)) (ENNReal.ofReal 4) haarTorus :=
    MemLp.of_bound (low ρ n p).continuous.aestronglyMeasurable _
      (ae_of_all _ (low ρ n p).norm_coe_le_norm)
  have ha := H.torus_Lp (show 1 ≤ (J:ℝ) by exact_mod_cast hJ) (by norm_num) hm
  rw [fourth_eq H hJ,fourth_eq H (by omega : 0 < n)]
  rw [low_nested H hJ hn] at ha
  norm_cast at ha

def gradAt (ρ : Plane → ℝ) (J : ℕ) (p : Phase) :=
  grad (2*J) (row ρ J (spectrum 0 p))

theorem cut_subset {J n : ℕ} (h : J ≤ n) : cut J ⊆ cut n :=
  fun _ hi => mem_cut.mpr ((mem_cut.mp hi).trans (by exact_mod_cast h))

theorem grad_nested (H : Cutoff ρ) (hJ : 0 < J) (hn : 2*J ≤ n) (p : Phase) :
    gradAt ρ J p ≤ gradAt ρ n p := by
  unfold gradAt grad
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (cut_subset (by omega : 2*J ≤ 2*n))
    (fun i _ _ => mul_nonneg (rate_pos i).le (sq_nonneg _)))
  refine Finset.sum_le_sum fun i hi => ?_
  have hh := H.one (show 0 < (n:ℝ) by exact_mod_cast (by omega : 0 < n))
    ((mem_cut.mp hi).trans (by exact_mod_cast hn))
  rw [row,row,show filterMode ρ n i = 1 from hh,one_mul]
  exact mul_le_mul_of_nonneg_left (filtered_le H J i _) (rate_pos _).le

end Kawasaki.Energy

