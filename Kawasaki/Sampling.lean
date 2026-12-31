import Kawasaki.TorusPowers
import Kawasaki.SmoothApprox

/-! §2, e:sampling. An alternative to differentiating a trigonometric
polynomial: reproduce its m-th power on a finer grid, choosing the fixed
m so that the cutoff operator constant costs at most two after taking roots. -/
open MeasureTheory Finset Filter Real
noncomputable section
namespace Kawasaki

def sampleSize (m M : ℕ) := 4*m*(M+1)

theorem sampleSize_card (m M : ℕ) :
    (Fintype.card (Grid (sampleSize m M)) : ℝ) = (8*m*(M+1)+1:ℝ)^2 := by
  rw [mesh_card,mesh,inv_pow,inv_inv,sampleSize]
  push_cast
  ring

theorem sampleSize_bound (m : ℕ) {C J : ℝ} (hC : 0 ≤ C) (hJ : 1 ≤ J) :
    (Fintype.card (Grid (sampleSize m ⌈C*J⌉₊)) : ℝ) ≤ (8*m*(C+2)+1)^2 * J^2 := by
  have hj : 0 < J := by linarith
  have ht := Nat.ceil_lt_add_one (by positivity : 0 ≤ C*J)
  rw [sampleSize_card,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith [mul_le_mul_of_nonneg_left
    (show (⌈C*J⌉₊:ℝ)+1 ≤ (C+2)*J by linarith) (Nat.cast_nonneg (α := ℝ) m)]

def SamplingAt (m : ℕ) := ∀ M : ℕ, ∀ f : C(Torus,ℂ), covers (freqBox M) (fourierT f) →
  ‖f‖ ≤ 2*‖fun x : Grid (sampleSize m M) => f (gridPoint x)‖

theorem Cutoff.sampling {ρ : Plane → ℝ} (h : Cutoff ρ) :
    ∃ m : ℕ, 0 < m ∧ SamplingAt m := by
  obtain ⟨C,hC,hb⟩ := h.grid_cutoff
  obtain ⟨m,hm,hcm⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (dyadic_top.eventually (eventually_ge_atTop C))).exists
  refine ⟨m,hm,fun M f hf => ?_⟩
  let N := sampleSize m M
  let g (x : Grid N) := f (gridPoint x)
  let J : ℝ := 2*m*((M:ℝ)+1)
  have hJ : 1 ≤ J := by
    unfold J
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hN : 2*J ≤ N := by unfold N J sampleSize; push_cast; exact le_of_eq (by ring)
  have hM : 2*((m*M:ℕ):ℝ) ≤ J := by unfold J; push_cast; linarith
  have ht : m*M ≤ N := by
    unfold N sampleSize; rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]; omega
  have he := h.grid_exact (by linarith : 0 < J) hM ht (hf.pow m)
  have hg (x : Grid N) : ‖(f^m) (gridPoint x)‖ ≤ ‖g‖^m := by
    rw [ContinuousMap.pow_apply,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm g _) m
  have hs := (hb _ hJ N hN).2.2 _ _ (by positivity : 0 ≤ ‖g‖^m) hg
  rw [he] at hs
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro v
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hm.ne').mp
  rw [mul_pow,← norm_pow,← ContinuousMap.pow_apply]
  exact (hs v).trans (mul_le_mul_of_nonneg_right hcm (by positivity))

theorem SamplingAt.power {m : ℕ} (h : SamplingAt m) {M : ℕ} {f : C(Torus,ℂ)}
    (hf : covers (freqBox M) (fourierT f)) {q : ℝ} (hq : 0 < q) :
    ‖f‖^q ≤ 2^q * ∑ x : Grid (sampleSize m M), ‖f (gridPoint x)‖^q := by
  let g (x : Grid (sampleSize m M)) := f (gridPoint x)
  apply (Real.rpow_le_rpow (norm_nonneg _) (h M f hf) hq.le).trans
  rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun y => ‖g y‖) univ_nonempty
  have he := (pi_norm_le_iff_of_nonneg (norm_nonneg (g x))).mpr fun y => hx y (mem_univ _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Real.rpow_le_rpow (norm_nonneg _) he hq.le).trans
    (single_le_sum (f := fun y => ‖g y‖^q) (fun _ _ => by positivity) (mem_univ x))

end Kawasaki
