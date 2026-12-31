import Kawasaki.ShellSums

/-! §2, e:kacsums. Absolute summation of the full symbol, including the
diagonal correction, and the resulting square sum bound. -/
open Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {N : ℕ} {γ R C D : ℝ} {F : Plane → ℝ}

theorem freqBox_card (N : ℕ) : ((freqBox N).card : ℝ) = (mesh N ^ 2)⁻¹ := by
  rw [card_freqBox, mesh, inv_pow, inv_inv]; push_cast; rfl

theorem Kac.abs_sum (K : Kac (Grid N)) (hγ : 0 < γ) (h1 : mesh N / γ ≤ 1)
    (hc : 0 < C)
    (h : ∀ k, InBox N k →
      |K.symbol (index N k)| ≤ C / (1 + mesh N / γ * freqLen k)^3 + D * γ^2) :
    ∑ k, |K.symbol k| ≤ (9*C + D) / (mesh N / γ)^2 := by
  have he := mesh_pos N
  have ht : 0 < mesh N / γ := div_pos he hγ
  have hle : 1 ≤ 1/(mesh N/γ)^2 := (one_le_div (by positivity)).mpr
    (pow_le_one₀ ht.le h1)
  rw [sum_index N (fun k => |K.symbol k|)]
  calc
    _ ≤ ∑ k ∈ freqBox N, (C * (1 / (1 + mesh N / γ * freqLen k)^3) + D*γ^2) := by
      refine sum_le_sum fun k hk => ?_
      rw [mul_one_div]; exact h _ (mem_freqBox.mp hk)
    _ ≤ C * (1 + 8 / (mesh N/γ)^2) + (mesh N^2)⁻¹ * (D*γ^2) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, freqBox_card]
      exact add_le_add (mul_le_mul_of_nonneg_left (decay_sum N ht) hc.le) le_rfl
    _ ≤ C * (1 / (mesh N/γ)^2 + 8 / (mesh N/γ)^2) + (mesh N^2)⁻¹ * (D*γ^2) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hle le_rfl) hc.le) le_rfl
    _ = _ := by field_simp; ring

theorem Kac.sq_sum (K : Kac (Grid N)) :
    ∑ k, K.symbol k ^ 2 ≤ ∑ k, |K.symbol k| := by
  refine sum_le_sum fun k _ => ?_
  rw [← sq_abs, sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (K.symbol_le k)

theorem Kac.square_bound (K : Kac (Grid N)) (x : Grid N) : K.symbol x^2 ≤ 1 := by
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (K.symbol_le _)

variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {d g b : ℝ}

theorem range_positive (hg : 0 < g) (b : ℝ) (N : ℕ) :
    0 < rangeParam g b (mesh N) := by
  have := mesh_pos N; unfold rangeParam; positivity

theorem RadialProfile.kacsums (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F)
    (hn : Tendsto size atTop atTop) (hg : 0 < g) (hd : 0 < d) (hb : 0 < b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n)))) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop,
      (∑ k, (K n).symbol k ^ 2 ≤ ∑ k, |(K n).symbol k|) ∧
      (∑ k, |(K n).symbol k| ≤ A*fluctScale d b (mesh (size n))) := by
  obtain ⟨B,hB,hdec⟩ := h.decay hf (fun n => range_positive hg b (size n))
    (rangeParam_limit hn g hb) (size_range hn hg hb hb') hk 3
  have hf0 := h.nonneg 0
  refine ⟨(9*B+2*F 0)*g^2/d^2, by positivity, ?_⟩
  have hr := range_limit (mesh_tendsto.comp hn) (fun _ => mesh_pos _) hb' g
  filter_upwards [hdec, hr.eventually (ge_mem_nhds zero_lt_one)] with n hd' h1
  refine ⟨(K n).sq_sum, ((K n).abs_sum (range_positive hg b _) h1 hB hd').trans ?_⟩
  have he := mesh_pos (size n)
  have ht : 0 < physRange g b (mesh (size n)) :=
    div_pos he (range_positive hg b _)
  change (9*B+2*F 0) / physRange g b (mesh (size n))^2 ≤ _
  rw [div_le_iff₀ (by positivity), mul_assoc, fluct_range he]
  exact le_of_eq (by field_simp)

end Kawasaki
