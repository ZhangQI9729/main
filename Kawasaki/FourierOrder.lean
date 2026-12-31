import Kawasaki.DerivativeDifference

/-! Quantitative continuity of Fourier decay in the classical test topology. -/
open MeasureTheory Filter Real UnitAddTorus
open scoped Topology ContDiff Real
noncomputable section
namespace Kawasaki.TorusDist
variable {u : Spectrum} {f : C(Torus,ℂ)} {k : Frequency} {m : ℕ}

def seminorm (φ : Test) (m : ℕ) :=
  ‖jets φ 0 1‖ + (‖Complex.reCLM‖ + ‖Complex.imCLM‖) * ‖jets φ m (m+1)‖ * 2^m

theorem difference_le (φ : Test) (m : ℕ) (i : Fin 2) {t : ℝ} (ht : 0 < t) (hl : t ≤ 1) :
    ‖differenceT (wrapT (t • unitVector i)) φ.val m‖ ≤
      (‖Complex.reCLM‖ + ‖Complex.imCLM‖) * ‖jets φ m (m+1)‖ * t^m := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro v
  obtain ⟨x,hx,rfl⟩ := wrapT_surj v
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [add_mul,add_mul]
  exact add_le_add (projected_bound φ Complex.reCLM m i ht hl x hx)
    (projected_bound φ Complex.imCLM m i ht hl x hx)

theorem test_bound (φ : Test) : ‖φ.val‖ ≤ ‖jets φ 0 1‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg (jets φ 0 1))).mpr fun v => ?_
  obtain ⟨x,hx,rfl⟩ := wrapT_surj v
  have he := (jets φ 0 1).norm_coe_le_norm
    ⟨x,by simpa only [Metric.mem_closedBall,dist_zero_right,Nat.cast_one]⟩
  change ‖iteratedFDeriv ℝ 0 (fun z => φ.val (wrapT z)) x‖ ≤ _ at he
  rwa [norm_iteratedFDeriv_zero] at he

theorem fourier_order (φ : Test) (m : ℕ) (k : Frequency) :
    (1+freqLen k)^m * ‖fourierT φ.val k‖ ≤ seminorm φ m := by
  unfold seminorm
  by_cases hk : k = 0
  · rw [hk,freqLen_zero,add_zero,one_pow,one_mul]
    exact ((fourierT_le _ _).trans (test_bound φ)).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨i,t,ht,hl,hs,hp⟩ := phase_step hk
  have he := (fourierT_le _ k).trans (difference_le φ m i ht hl)
  rw [fourierT_difference,norm_mul,norm_pow] at he
  have hw := (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n := m) hp)).trans he
  have hn := freqLen_nonneg k
  apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (1+freqLen k)^m)).trans
  rw [mul_left_comm,← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs m) (by positivity)).trans
    (le_add_of_nonneg_left (norm_nonneg (jets φ 0 1)))

end Kawasaki.TorusDist

