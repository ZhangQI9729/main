import Kawasaki.GridFading
import Kawasaki.BlockCost

/-! Passage from the moment estimates to every finite real Lᵖ norm. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Auxiliary
variable {ι : Type} {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
  {l : Filter ι} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {N : ι → ℕ} {f : ∀ i, Ω i → Grid (N i) → ℝ} {x : ∀ i, Ω i → ℝ}
  {s r : ℝ} {ρ : Plane → ℝ}

theorem gn_cont (ρ : Plane → ℝ) (s : ℝ) (n : ℕ) :
    Continuous (fun f : Grid n → ℝ => gn ρ s f) := by
  apply Continuous.finset_sup'_apply (gridLevels_nonempty n)
  intro j _
  apply continuous_const.mul
  apply Continuous.norm
  apply continuous_pi
  intro z
  simp only [gridBlock,gridOp_conv,convGrid,cx]
  fun_prop

theorem grid_sup (H : Cutoff ρ) (hs : 0 ≤ s) :
    ∃ C, 0 < C ∧ ∀ n, 16 ≤ n → ∀ f : Grid n → ℝ, gn ρ (-s) f ≤ C*‖f‖ := by
  obtain ⟨C,hc,hb⟩ := H.block_moment (le_refl 0)
  refine ⟨C,hc,fun n hn f => gridNorm_le.mpr fun j hj => ?_⟩
  have he := (hb n hn).2 j hj
  rw [weight_rpow,rpow_zero,one_mul] at he
  apply (mul_le_of_le_one_left (norm_nonneg _) (weight_nonpos (neg_nonpos.mpr hs) j)).trans
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc.le (norm_nonneg _))).mpr
  intro z
  exact gridOp_Linfty he (norm_nonneg _) (fun y => show ‖cx f y‖ ≤ ‖f‖ by
    rw [cx,Complex.norm_real]; exact norm_le_pi_norm _ _) z

theorem GridMom.of_sup (H : Cutoff ρ) (hs : 0 ≤ s) (hn : Tendsto N l atTop)
    (hm : Moments l P (fun i w => ‖f i w‖)) : GridMom l P ρ (-s) f := by
  obtain ⟨C,_,he⟩ := grid_sup H hs
  apply ((Moments.const C).mul hm).mono
  filter_upwards [hn.eventually (eventually_ge_atTop 16)] with n hn'
  refine ae_of_all _ fun w => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  exact (he _ hn' (f n w)).trans (le_abs_self _)

theorem Moments.lp (h : Moments l P x) (hr : 0 < r)
    (hi : ∀ᶠ i in l, AllLp (P i) (x i)) :
    ∃ C, 0 < C ∧ ∀ᶠ i in l, lpNorm (x i) (ENNReal.ofReal r) (P i) ≤ C := by
  have hp := Nat.ceil_pos.mpr hr
  obtain ⟨A,hA,hu⟩ := h _ hp
  refine ⟨A^((⌈r⌉₊:ℝ)⁻¹),by positivity,?_⟩
  filter_upwards [hi,hu] with i h₀ he
  apply lower_lp h₀ (by positivity) hr (Nat.le_ceil r)
  rw [rpow_inv_natCast_pow hA.le hp.ne']
  simp only [← Real.norm_eq_abs] at he
  exact he.integral (by simpa only [rpow_natCast] using h₀.norm_rpow (Nat.cast_nonneg ⌈r⌉₊))

theorem Fading.lp (h : Fading l P x) (hr : 0 < r)
    (hi : ∀ᶠ i in l, AllLp (P i) (x i)) :
    Tendsto (fun i => lpNorm (x i) (ENNReal.ofReal r) (P i)) l (𝓝 0) := by
  have hp := Nat.ceil_pos.mpr hr
  apply tendsto_order.2
  refine ⟨fun _ hε => Eventually.of_forall fun _ => hε.trans_le lpNorm_nonneg,fun ε hε => ?_⟩
  filter_upwards [hi,h _ hp ((ε/2)^⌈r⌉₊) (by positivity)] with i h₀ he
  refine lt_of_le_of_lt (lower_lp h₀ (half_pos hε).le hr (Nat.le_ceil r) ?_) (half_lt_self hε)
  simp only [← Real.norm_eq_abs] at he
  exact he.integral (by simpa only [rpow_natCast] using h₀.norm_rpow (Nat.cast_nonneg ⌈r⌉₊))

end Kawasaki.Auxiliary
