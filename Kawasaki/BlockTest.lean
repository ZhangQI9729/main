import Kawasaki.BoxBounds
import Kawasaki.ModeModulus
import Kawasaki.Sampling

/-! Exact lattice realization of a block evaluated at an arbitrary
continuous torus point, including blocks cut by the edge of the box. -/
open MeasureTheory Finset Real
noncomputable section
namespace Kawasaki
variable {N j : ℕ} {ρ : Plane → ℝ}

def activeBox (N j : ℕ) := freqBox N ∩ freqBox (2^(j+1))

def blockTest (ρ : Plane → ℝ) (j : ℕ) (c : ℂ) (v : Torus) (k : Frequency) : ℂ :=
  c * (band ρ j (-k) * charT (-k) v)

theorem blockTest_norm (h : Cutoff ρ) {c : ℂ} (hc : ‖c‖ ≤ 1) (v : Torus) (k : Frequency) :
    ‖blockTest ρ j c v k‖ ≤ 1 := by
  rw [blockTest,norm_mul,norm_mul,charT_abs,mul_one,Complex.norm_real,norm_eq_abs,
    abs_of_nonneg (h.band_nonneg _ _)]
  exact mul_le_one₀ hc (h.band_nonneg _ _) (h.band_le_one _ _)

theorem block_pair (f : Grid N → ℝ) (ρ : Plane → ℝ) (j : ℕ) (c : ℂ) (v : Torus) :
    (c * block ρ j (fourierT (extension (fun x => (f x : ℂ)))) v).re =
      gridPair (mesh N) f (gridPoly N (activeBox N j) (blockTest ρ j c v)) := by
  unfold gridPoly
  rw [block,trigSum_eval,mul_sum,Complex.re_sum,gridPair_sum]
  let u := fourierT (extension (fun x => (f x : ℂ)))
  trans ∑ k ∈ activeBox N j, (c * ((band ρ j k * u k) * charT k v)).re
  · symm
    refine sum_subset inter_subset_right fun k hk hn => ?_
    have ht : k ∉ freqBox N := fun hh => hn (mem_inter.mpr ⟨hh,hk⟩)
    simp [u,extension_coeff,ht]
  refine sum_bij' (fun k _ => -k) (fun k _ => -k)
    (fun k hk => by simpa [activeBox] using hk) (fun k hk => by simpa [activeBox] using hk)
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) ?_
  intro k hk
  rw [pair_wave,index_neg,neg_neg,blockTest,neg_neg]
  unfold u
  rw [extension_coeff,if_pos (mem_inter.mp hk).1]
  congr 1
  ring

def blockVariance (a d : ℝ) := 4/(a*d^2) * (1600*π^2)

theorem active_sum (N j : ℕ) :
    ∑ k ∈ activeBox N j, omega k ≤ (1600*π^2)*((2:ℝ)^j)^4 := by
  have h1 := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)
  have he (k : Frequency) (hk : k ∈ freqBox (2^(j+1))) :
      omega k ≤ 4*π^2*(4*(2:ℝ)^j)^2 := by
    rw [omega_eq,← freqLen_sq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (freqLen_nonneg k)
    exact (freqLen_box (mem_freqBox.mp hk)).trans_eq (by push_cast; ring)
  apply (sum_le_sum_of_subset_of_nonneg (show activeBox N j ⊆ freqBox (2^(j+1)) from
    inter_subset_right) (fun _ _ _ => omega_nonneg _)).trans
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul,card_freqBox]
  push_cast
  rw [pow_succ]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith : 2*((2:ℝ)^j*2)+1 ≤ 5*2^j) 2) (by positivity))
  exact le_of_eq (by ring)

namespace Kac
variable (K : Kac (Grid N)) (d b : ℝ)

def blockValue (ρ : Plane → ℝ) (j : ℕ) (σ : Config (Grid N)) :=
  block ρ j (fourierT (extension (fun x => (K.gridX d b σ x : ℂ))))

def blockEval (ρ : Plane → ℝ) (j : ℕ) (c : ℂ) (v : Torus) (σ : Config (Grid N)) :=
  (c * K.blockValue d b ρ j σ v).re

theorem blockEval_eq (ρ : Plane → ℝ) (j : ℕ) (c : ℂ) (v : Torus) :
    K.blockEval d b ρ j c v = K.observable d b (activeBox N j) (blockTest ρ j c v) :=
  funext fun σ => block_pair (K.gridX d b σ) ρ j c v

theorem block_covers (h : Cutoff ρ) (j : ℕ) (σ : Config (Grid N)) :
    covers (freqBox (2^(j+1))) (fourierT (K.blockValue d b ρ j σ)) := by
  intro k hk
  rw [blockValue,h.block_coeff,not_ne_iff.mp (mt h.band_mem hk),Complex.ofReal_zero,zero_mul]

end Kac
end Kawasaki
