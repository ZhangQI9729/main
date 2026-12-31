import Kawasaki.DistributionPair
import Kawasaki.TorusPowers

/-! §2, e:contdual. Identify the distribution pairing block by block
and prove the estimate using at most three neighbouring indices. -/
open Finset Real MeasureTheory
noncomputable section
namespace Kawasaki

def torusL1 (f : C(Torus,ℂ)) := ∫ v, ‖f v‖ ∂haarTorus

def besov11Term (ρ : Plane → ℝ) (s : ℝ) (w : Spectrum) (j : ℕ) :=
  dyadicWeight s j * torusL1 (block ρ j w)

theorem torusL1_nonneg (f : C(Torus,ℂ)) : 0 ≤ torusL1 f := integral_nonneg fun _ => norm_nonneg _

theorem torusL1_le (f : C(Torus,ℂ)) : torusL1 f ≤ ‖f‖ := by
  have ht := integral_mono (f.continuous.norm.integrable_of_hasCompactSupport
    (μ := haarTorus) (HasCompactSupport.of_compactSpace _)) (integrable_const ‖f‖)
    (fun v => f.norm_coe_le_norm v)
  simpa only [torusL1,integral_const,probReal_univ,one_smul] using ht

theorem bilinear_bound (f g : C(Torus,ℂ)) :
    ‖fourierT (f*g) 0‖ ≤ torusL1 f * ‖g‖ := by
  simp only [fourierT,ContinuousMap.mul_apply,charT_zero,ContinuousMap.one_apply,map_one,mul_one]
  exact kernel_sup (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    le_rfl (norm_nonneg _) (ae_of_all _ g.norm_coe_le_norm)

variable {ρ : Plane → ℝ} {s M : ℝ} {u w : Spectrum}

theorem besov11_nonneg (ρ : Plane → ℝ) (s : ℝ) (w : Spectrum) (j : ℕ) :
    0 ≤ besov11Term ρ s w j := mul_nonneg (weight_pos _ _).le (torusL1_nonneg _)

theorem Rapid.besov11 (hw : Rapid w) (h : Cutoff ρ) (s : ℝ) :
    Summable (besov11Term ρ s w) :=
  (hw.block_summable h s).of_nonneg_of_le (besov11_nonneg _ _ _)
    (fun j => mul_le_mul_of_nonneg_left (torusL1_le (block ρ j w)) (weight_pos _ _).le)

theorem Cutoff.block_support (h : Cutoff ρ) (j : ℕ) (w : Spectrum) :
    covers (freqBox (2^(j+1))) (fourierT (block ρ j w)) := by
  intro k hk
  rw [h.block_coeff, not_ne_iff.mp (mt h.band_mem hk),Complex.ofReal_zero,zero_mul]

theorem Cutoff.pair_neighbours (h : Cutoff ρ) (j : ℕ) (u w : Spectrum) :
    pairT u (fourierT (block ρ j w)) =
      ∑ i ∈ neighbours j, fourierT (block ρ j w * block ρ i u) 0 := by
  rw [pairT, tsum_eq_sum (s := freqBox (2^(j+1))) (fun k hk => by
    rw [h.block_support _ _ k hk,mul_zero])]
  simp only [fourierT_mul_finite (h.block_support j w), zero_sub]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [h.block_coeff, ← mul_sum, ← sum_mul, ← Complex.ofReal_sum]
  by_cases hk : band ρ j k = 0
  · simp [hk]
  rw [h.band_neighbours hk,Complex.ofReal_one,one_mul,mul_comm]

theorem BesovBound.pair_block (hu : BesovBound ρ (-s) u M) (h : Cutoff ρ)
    (w : Spectrum) (j : ℕ) :
    ‖pairT u (fourierT (block ρ j w))‖ ≤
      3 * 64^|s| * M * besov11Term ρ s w j := by
  have hm := hu.nonneg
  rw [h.pair_neighbours]
  apply (norm_sum_le _ _).trans
  have ht (i : ℕ) (hi : i ∈ neighbours j) :
      ‖fourierT (block ρ j w * block ρ i u) 0‖ ≤ 64^|s| * M * besov11Term ρ s w j := by
    obtain ⟨ha,hb⟩ := mem_neighbours.mp hi
    have hi' := hu.block_le i
    rw [neg_neg] at hi'
    apply (bilinear_bound _ _).trans
    apply (mul_le_mul_of_nonneg_left (hi'.trans
      (mul_le_mul_of_nonneg_right (nearby_weight s (by omega : i ≤ j+6)
        (by omega : j ≤ i+6)) hm)) (torusL1_nonneg _)).trans
    rw [besov11Term]
    exact le_of_eq (by ring)
  apply (sum_le_sum ht).trans
  rw [sum_const,nsmul_eq_mul, mul_assoc 3, mul_assoc 3]
  have := besov11_nonneg ρ s w j
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_neighbours j) (by positivity)

theorem Cutoff.continuous_duality (h : Cutoff ρ) (hs : 0 < s)
    (hu : BesovBound ρ (-s) u M) {f : C(Torus,ℂ)} (hf : SmoothT f) :
    Summable (besov11Term ρ s (fourierT f)) ∧
    ‖pairT u (fourierT f)‖ ≤ 3*64^|s| * M * ∑' j, besov11Term ρ s (fourierT f) j := by
  have ha := hf.rapid.besov11 h s
  have he := h.pair_sum (hu.pair_summable h hs.le hf.rapid)
  refine ⟨ha,?_⟩
  rw [← he.tsum_eq,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm he.summable.norm).trans
    (he.summable.norm.tsum_le_tsum (hu.pair_block h _) (ha.mul_left _))

end Kawasaki
