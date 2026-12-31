import Kawasaki.LebesgueConstant

/-! §2. The exact grid Besov norm. The remaining continuous frequencies
of a grid extension fit into six levels beyond gridTop. -/
open Finset Real
noncomputable section
namespace Kawasaki

theorem gridLevels_nonempty (N : ℕ) : (gridLevels N).Nonempty :=
  ⟨0,mem_range.mpr (by omega)⟩

def gridNorm {N : ℕ} (ρ : Plane → ℝ) (s : ℝ) (f : Grid N → ℂ) :=
  (gridLevels N).sup' (gridLevels_nonempty N) (fun j => dyadicWeight s j * ‖gridBlock ρ j f‖)

variable {N i j : ℕ} {ρ : Plane → ℝ}

theorem gridNorm_le {s B : ℝ} {f : Grid N → ℂ} :
    gridNorm ρ s f ≤ B ↔ ∀ j ∈ gridLevels N, dyadicWeight s j * ‖gridBlock ρ j f‖ ≤ B :=
  sup'_le_iff _ _

theorem gridNorm_bound (ρ : Plane → ℝ) (s : ℝ) (f : Grid N → ℂ) (hj : j ∈ gridLevels N) :
    dyadicWeight s j * ‖gridBlock ρ j f‖ ≤ gridNorm ρ s f :=
  le_sup' (fun i => dyadicWeight s i * ‖gridBlock ρ i f‖) hj

theorem gridNorm_nonneg (ρ : Plane → ℝ) (s : ℝ) (f : Grid N → ℂ) : 0 ≤ gridNorm ρ s f :=
  (mul_nonneg (weight_pos s 0).le (norm_nonneg _)).trans
    (gridNorm_bound ρ s f (mem_range.mpr (by omega : 0 < gridTop N + 2)))

theorem grid_ceiling (N : ℕ) : ∀ k ∈ freqBox N, freqLen k ≤ (2:ℝ)^(gridTop N+6) := by
  intro k hk
  have hl := gridTop_lower N
  rw [pow_succ] at hl
  apply (freqLen_box (mem_freqBox.mp hk)).trans
  exact_mod_cast (show 2*N ≤ 2^(gridTop N+6) by rw [pow_add]; omega)

theorem nearby_weight (s : ℝ) (hi : i ≤ j+6) (hj : j ≤ i+6) :
    dyadicWeight s i ≤ 64^|s| * dyadicWeight s j := by
  have hb (a b : ℕ) (hab : a ≤ b+6) : (2:ℝ)^a ≤ 64*(2:ℝ)^b := by
    apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hab).trans
    rw [pow_add]; ring_nf; exact le_rfl
  rw [weight_rpow,weight_rpow]
  exact power_ratio (by positivity) (by positivity) (by norm_num) (hb i j hi) (hb j i hj) _

theorem gridBlock_scaled (ρ : Plane → ℝ) (s : ℝ) (f : Grid N → ℂ)
    (hi : i ∈ gridLevels N) (hij : i ≤ j+6) (hji : j ≤ i+6) :
    dyadicWeight s j * ‖gridBlock ρ i f‖ ≤ 64^|s| * gridNorm ρ s f := by
  apply (mul_le_mul_of_nonneg_right (nearby_weight s hji hij) (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (gridNorm_bound _ _ _ hi) (by positivity)

theorem extension_add (f g : Grid N → ℂ) : extension (f+g) = extension f + extension g := by
  ext v
  simp only [extension,trigSum_eval,dft,rawFT,Pi.add_apply,add_mul,sum_add_distrib,
    add_div,ContinuousMap.add_apply]

theorem extension_sum {I : Type*} (S : Finset I) (f : I → Grid N → ℂ) :
    extension (∑ i ∈ S, f i) = ∑ i ∈ S, extension (f i) := by
  ext v
  simp only [extension,trigSum_eval,dft,rawFT,sum_apply,sum_mul,
    sum_div,ContinuousMap.sum_apply]
  conv_lhs =>
    arg 2; ext k; rw [sum_comm]
  rw [sum_comm]

theorem Cutoff.extension_last (h : Cutoff ρ) (f : Grid N → ℂ) :
    extension (gridBlock ρ (gridTop N+1) f) =
      ∑ j ∈ Ico (gridTop N+1) (gridTop N+7), block ρ j (fourierT (extension f)) := by
  have hf := gridBlock_sum ρ f
  rw [gridLevels,sum_range_succ] at hf
  have he : ∑ j ∈ range (gridTop N+1), extension (gridBlock ρ j f) =
      ∑ j ∈ range (gridTop N+1), block ρ j (fourierT (extension f)) :=
    sum_congr rfl fun _ hj => h.gridBlock_ext (Nat.le_of_lt_succ (mem_range.mp hj)) f
  have hs := congrArg extension hf
  rw [extension_add,extension_sum,he] at hs
  rw [sum_Ico_eq_sub _ (by omega), h.reconstruct (extension_covers f) (gridTop N+6)
    (grid_ceiling N),← extension_fourier]
  exact eq_sub_of_add_eq' hs

end Kawasaki
