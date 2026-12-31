import Kawasaki.BandWeights

/-! §2, first assertion of e:gridsob, with the Sobolev weight of the
continuous torus and exact ε² normalization on grid L². -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {N : ℕ} {ρ : Plane → ℝ}

def gridL2Sq (f : Grid N → ℂ) := mesh N ^ 2 * ∑ x, ‖f x‖^2

def gridHSq (s : ℝ) (f : Grid N → ℂ) :=
  ∑ k ∈ freqBox N, (1+omega k)^s * ‖dft f (index N k)‖^2

def blockHSq (ρ : Plane → ℝ) (s : ℝ) (f : Grid N → ℂ) :=
  ∑ j ∈ gridLevels N, dyadicWeight (2*s) j * gridL2Sq (gridBlock ρ j f)

theorem gridL2_fourier (f : Grid N → ℂ) :
    gridL2Sq f = ∑ k ∈ freqBox N, ‖dft f (index N k)‖^2 := by
  rw [← sum_index N (fun k => ‖dft f k‖^2), ← parseval, mesh_card, div_inv_eq_mul, mul_comm]
  rfl

theorem gridBlock_fourier (ρ : Plane → ℝ) (j : ℕ) (f : Grid N → ℂ) :
    gridL2Sq (gridBlock ρ j f) =
    ∑ k ∈ freqBox N, gridBand ρ N j k ^ 2 * ‖dft f (index N k)‖^2 := by
  rw [gridL2_fourier]
  refine sum_congr rfl fun k hk => ?_
  rw [gridBlock,gridOp_dft,centered_index (mem_freqBox.mp hk),norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem blockHSq_fourier (ρ : Plane → ℝ) (s : ℝ) (f : Grid N → ℂ) :
    blockHSq ρ s f = ∑ k ∈ freqBox N,
      (∑ j ∈ gridLevels N, dyadicWeight (2*s) j * gridBand ρ N j k ^ 2) *
        ‖dft f (index N k)‖^2 := by
  simp only [blockHSq,gridBlock_fourier,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

theorem Cutoff.grid_sobolev (h : Cutoff ρ) (s : ℝ) (f : Grid N → ℂ) :
    gridHSq s f ≤ 2 * sobConstant^|s| * blockHSq ρ s f ∧
    blockHSq ρ s f ≤ sobConstant^|s| * gridHSq s f := by
  rw [blockHSq_fourier,gridHSq,mul_sum,mul_sum]
  constructor
  · refine sum_le_sum fun k hk => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.grid_weight_sum hk s).1 (sq_nonneg _)
  · refine sum_le_sum fun k hk => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.grid_weight_sum hk s).2 (sq_nonneg _)

end Kawasaki
