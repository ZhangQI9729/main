import Kawasaki.BlockCost

/-! §6 uniform-in-time block estimate. Only the static norm at
regularity -s/4 enters. -/
open MeasureTheory Filter Finset Real
noncomputable section
namespace Kawasaki
open JumpSystem
variable {ρ : Plane → ℝ} {N : ℕ} {H : Cutoff ρ} {a b d p C A T s : ℝ}

theorem extendedMoments.real_power {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    {β : ℕ → ℝ} {m : ℕ → ℤ} {f : ∀ n, Config (Grid (size n)) → Grid (size n) → ℝ}
    (hm : extendedMoments H size K β m f) (hs : 0 < s) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ∑ σ, (K n).gibbs (β n) (m n) σ * ‖extendField H (-s) (f n σ)‖^p ≤ C := by
  obtain ⟨q,hq⟩ := exists_nat_gt p
  obtain ⟨B,hB,hb⟩ := hm s hs q
  refine ⟨1+B,by positivity,?_⟩
  filter_upwards [hb] with n hn
  refine le_trans ?_ (add_le_add ((K n).gibbs_sum_le (β n) (m n)) hn)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro σ _
  let x := ‖extendField H (-s) (f n σ)‖
  have hx : 0 ≤ x := norm_nonneg _
  rw [← mul_one_add]
  apply mul_le_mul_of_nonneg_left _ ((K n).gibbs_nonneg _ _ _)
  rcases le_total x 1 with hu|hu
  · exact le_add_of_le_of_nonneg (rpow_le_one hx hu hp) (by positivity)
  exact le_add_of_nonneg_of_le zero_le_one ((rpow_le_rpow_of_exponent_le hu hq.le).trans_eq
    (rpow_natCast _ _))

namespace Equilibrium
variable {K : Kac (Grid N)} {β : ℝ} {m : ℤ} {ha : 0 < a}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)} (h : Equilibrium K β m ha b μ X)
include h

omit [IsProbabilityMeasure μ] in
theorem block_fixed (hp : 0 ≤ p)
    (hb : ∑ σ, K.gibbs β m σ * ‖extendField H (-(s/4)) (K.gridX d b σ)‖^p ≤ C)
    (j : ℕ) (t : ℝ) :
    (∫ w, ‖K.blockValue d b ρ j (X t w)‖^p ∂μ) ≤ C * dyadicWeight (s*p/4) j := by
  rw [h.chain.marginal t (fun σ => ‖K.blockValue d b ρ j σ‖^p)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (weight_pos _ _).le)
  rw [sum_mul]
  refine sum_le_sum fun σ _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (K.gibbs_nonneg _ _ _)
  have he : ‖K.blockValue d b ρ j σ‖ ≤ dyadicWeight (s/4) j *
      ‖extendField H (-(s/4)) (K.gridX d b σ)‖ := by
    simpa only [neg_neg] using finite_block_le H (-(s/4))
      (extension_covers (fun x => (K.gridX d b σ x : ℂ))) j
  apply (rpow_le_rpow (norm_nonneg _) he hp).trans_eq
  rw [mul_rpow (weight_pos _ _).le (norm_nonneg _),weight_power,
    show s/4*p=s*p/4 by ring,mul_comm]

theorem block_peak {l : ℕ} (hl : SamplingAt l) (hd : 0 < d) (hb : 1/2 ≤ b)
    (hk : K.TranslationInvariant) (hA : 0 ≤ A)
    (he : ∑ i, |K.symbol i| ≤ A*fluctScale d b (mesh N))
    (hp : 2 ≤ p) (hT : 0 ≤ T) (hc : 0 ≤ C)
    (hm : ∑ σ, K.gibbs β m σ * ‖extendField H (-(s/4)) (K.gridX d b σ)‖^p ≤ C)
    (j : ℕ) :
    (∫ w, peak (fun t w => ‖K.blockValue d b ρ j (X t w)‖) 0 T w ^ p ∂μ) ≤
      levelCost T p C s ((24*l+1)^2) (blockVariance a d) (8*A*d) j := by
  have hp' : 0 < p := by linarith
  have hv := blockVariance_pos ha hd
  have hu : 0 ≤ 8*A*d := by positivity
  refine h.chain.sampling_peak hT hp' (weight_pos (-6) j) (weight_nonpos (by norm_num) j)
    hl (K.block_covers d b H j) (sample_count _ _) (mul_nonneg hc (weight_pos _ _).le)
    (h.block_fixed hp'.le hm j) ?_ ?_
  · have := lzCost_pos hp
    simp only [weight_rpow]
    positivity
  intro t c hc' v
  have hq := Kac.heat_increments (a := t) h.chain (le_add_of_nonneg_right (weight_pos (-6) j).le)
    hp (mul_nonneg hv.le (weight_pos _ _).le) (mul_nonneg hu (weight_pos _ _).le)
    (K.block_bounds β m ha hd hb H hk hA he j hc' v)
  rw [add_sub_cancel_left] at hq
  exact hq

end Equilibrium
end Kawasaki
