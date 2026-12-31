import Kawasaki.ProjectionChange

/-! Transfer positive scalar moment bounds through norm estimates and finite sums. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T M D s : ℝ} {p m r L : ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → C(Window T,Spectrum)}
variable {E V : Type} [NormedAddCommGroup E] [NormedAddCommGroup V]
  {F : Ω → E} {G : Ω → V} {q j J n : ℕ} {A B C t : ℝ}

omit [IsProbabilityMeasure P] in
theorem all_norm (h : AllLp P F) : AllLp P (fun w => ‖F w‖) :=
  fun p hp => (h p hp).norm

theorem aggregate {ι : Type} {u : ι → Ω → ℝ} (S : Finset ι) (hq : 0 < q)
    (hf : AllLp P F) (hu : ∀ i ∈ S, AllLp P (u i)) (hn : ∀ i ∈ S, ∀ w, 0 ≤ u i w)
    (he : ∀ᵐ w ∂P, ‖F w‖ ≤ ∑ i ∈ S, u i w) :
    (∫ w, ‖F w‖^q ∂P) ≤ (S.card:ℝ)^q * ∑ i ∈ S, ∫ w, (u i w)^q ∂P := by
  have hi (i) (h : i ∈ S) := ((hu i h).npow q).integrable
  rw [← integral_finset_sum S hi,← integral_const_mul]
  refine integral_mono_ae (TimeGrid.norm_int hf _) ((integrable_finset_sum S hi).const_mul _) ?_
  filter_upwards [he] with w hw
  by_cases hs : S.Nonempty
  · obtain ⟨i,h,hm⟩ := S.exists_max_image (fun i => u i w) hs
    have hh := hw.trans (sum_le_sum hm)
    rw [sum_const,nsmul_eq_mul] at hh
    apply (pow_le_pow_left₀ (norm_nonneg _) hh _).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun k hk => pow_nonneg (hn k hk w) q) h)
      (by positivity)
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty] at hw
  rw [norm_eq_zero.mp (le_antisymm hw (norm_nonneg _)),norm_zero,zero_pow hq.ne',
    not_nonempty_iff_eq_empty.mp hs,sum_empty,mul_zero]

theorem product_moment (hf : AllLp P F) (hg : AllLp P G) (p j : ℕ) :
    (∫ w, (‖F w‖^j*‖G w‖)^(2*p) ∂P) ≤
      √(∫ w, ‖F w‖^(2*(j*(2*p))) ∂P) * √(∫ w, ‖G w‖^(2*(2*p)) ∂P) := by
  have hh := real_cauchy (((all_norm hf).npow (j*(2*p))) 2 (by norm_num))
    (((all_norm hg).npow (2*p)) 2 (by norm_num))
  simp only [abs_of_nonneg (pow_nonneg (norm_nonneg _) _),← pow_mul] at hh
  simp only [mul_pow,← pow_mul]
  rwa [Nat.mul_comm 2 (j*(2*p)),Nat.mul_comm 2 (2*p)]

end Kawasaki.Wick

