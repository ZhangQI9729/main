import Kawasaki.CanonicalPrep

/-! l:mom with all real exponents, a bound on the whole sequence,
and the literal iterated limsup of the finite-space Lᵖ norm. -/
open MeasureTheory Filter Real Finset
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {a d b s p D : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β C : ℕ → ℝ} {m : ℕ → ℤ}
    {f : ∀ n, Config (Grid (size n)) → Grid (size n) → ℝ} {j : ℕ}
    {M A : ℝ} {F : Plane → ℝ} {g R : ℝ}

theorem all_of_tail {u : ℕ → ℝ} {C : ℝ} (hc : 0 < C) (hu : ∀ᶠ n in atTop, u n ≤ C) :
    ∃ A, 0 < A ∧ ∀ n, u n ≤ A := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp hu
  obtain ⟨B,hB⟩ := ((Set.finite_Iio n).image u).bddAbove
  refine ⟨max C B,hc.trans_le (le_max_left _ _),fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact (hB (Set.mem_image_of_mem u hi)).trans (le_max_right _ _)
  exact (hn _ hi).trans (le_max_left _ _)

theorem iter_limsup {u : ℕ × ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop, ∀ᶠ n in atTop, u (J,n) ≤ ε) :
    Tendsto (fun J => limsup (fun n => u (J,n)) atTop) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [h 1 zero_lt_one] with j hj
    exact ha.trans_le (le_limsup_of_le (isBoundedUnder_of_eventually_le hj) fun b hb => by
      obtain ⟨n,hn⟩ := hb.exists
      exact (hu (j,n)).trans hn)
  intro ε hε
  filter_upwards [h _ (half_pos hε)] with j hj
  exact lt_of_le_of_lt (limsup_le_of_le ((isBoundedUnder_of_eventually_ge (f := atTop) (u := fun n => u (j,n))
    (Eventually.of_forall fun n => hu (j,n))).isCoboundedUnder_le)
    hj) (half_lt_self hε)

def UniformGibbs (H : Cutoff ρ) (size : ℕ → ℕ) (K : ∀ n, Kac (Grid (size n)))
    (β : ℕ → ℝ) (m : ℕ → ℤ) (f : ∀ n, Config (Grid (size n)) → Grid (size n) → ℝ) :=
  ∀ s : ℝ, 0 < s → ∀ p : ℝ, 1 ≤ p → ∃ C, 0 < C ∧ ∀ n,
    ∑ σ, (K n).gibbs (β n) (m n) σ * ‖extendField H (-s) (f n σ)‖^p ≤ C

theorem extendedMoments.uniform (h : extendedMoments H size K β m f) :
    UniformGibbs H size K β m f := by
  intro s hs p hp
  obtain ⟨C,hC,he⟩ := h _ hs ⌈p⌉₊
  apply all_of_tail (show (0:ℝ) < 1 + C by positivity)
  filter_upwards [he] with n hn
  refine le_trans ?_ (add_le_add ((K n).gibbs_sum_le (β n) (m n)) hn)
  rw [← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  rw [← mul_one ((K n).gibbs _ _ σ),mul_assoc,mul_assoc,one_mul,one_mul,← mul_add]
  apply mul_le_mul_of_nonneg_left _ ((K n).gibbs_nonneg _ _ _)
  rcases le_total ‖extendField H (-s) (f n σ)‖ 1 with h'|h'
  · exact le_add_of_le_of_nonneg (rpow_le_one (norm_nonneg _) h' (zero_le_one.trans hp))
      (by positivity)
  exact le_add_of_nonneg_of_le zero_le_one
    ((rpow_le_rpow_of_exponent_le h' (Nat.le_ceil p)).trans_eq (rpow_natCast _ _))

def WickNormLimit (H : Cutoff ρ) (size : ℕ → ℕ) (K : ∀ n, Kac (Grid (size n)))
    (β : ℕ → ℝ) (m : ℕ → ℤ) (D d b : ℝ) (C : ℕ → ℝ) (j : ℕ) :=
  ∀ s : ℝ, 0 < s → ∀ p : ℝ, 1 ≤ p → Tendsto (fun J => limsup (fun n =>
    (∑ σ, (K n).gibbs (β n) (m n) σ *
      ‖extendField H (-s) ((K n).wickError ρ D d b (C n) j J σ)‖ ^ p) ^ p⁻¹)
       atTop) atTop (𝓝 0)

theorem StaticApproximation.norm_limit (h : StaticApproximation H size K β m D d b C j) :
    WickNormLimit H size K β m D d b C j := by
  intro s hs p hp
  have hp' := zero_lt_one.trans_le hp
  let f (i : ℕ × ℕ) := ∑ σ, (K i.2).gibbs (β i.2) (m i.2) σ *
    ‖extendField H (-s) ((K i.2).wickError ρ D d b (C i.2) j i.1 σ)‖ ^ p
  have hf i : 0 ≤ f i := sum_nonneg fun _ _ =>
    mul_nonneg ((K i.2).gibbs_nonneg _ _ _) (rpow_nonneg (norm_nonneg _) _)
  apply iter_limsup (u := fun i => f i ^ p⁻¹) (fun i => rpow_nonneg (hf i) _)
  intro ε hε
  filter_upwards [h s hs p hp (ε^p) (by positivity)] with J hJ
  filter_upwards [hJ] with n hn
  apply (rpow_le_rpow (hf (J,n)) hn (by positivity : 0 ≤ p⁻¹)).trans
  rw [← rpow_mul hε.le,mul_inv_cancel₀ hp'.ne',rpow_one]

end Kawasaki
