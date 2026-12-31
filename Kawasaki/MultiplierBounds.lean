import Kawasaki.MultiplierMax

/-! Reduction from the maximum over endpoints to the pointwise norm hypotheses. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki
open Kac
variable {N : ℕ} {k : Kac (Grid N)} {P : Grid N → ℝ} {β γ u p a L ζ : ℝ}
  {W f : Config (Grid N) → ℝ} {m : ℤ} {j : ℕ}

theorem multiplier_bounds {F : Grid N → Config (Grid N) → ℝ} (hl : 0 < L)
    (h2 : multiplierSize k β m P F L 2 ≤ a) (h4 : multiplierSize k β m P F L 4 ≤ a) :
    (∀ x, rms (k.gibbs β m) (F x) ≤ a) ∧
    (∀ x, rms (k.gibbs β m) (fun σ => F x σ^2) ≤ a^2) ∧
    ∀ z, P z ≠ 0 → ∀ x,
      rms (k.gibbs β m) (fun σ => F x σ - F x (exch x (x+z) σ)) ≤ a * (L^2)⁻¹ := by
  have h (x : Grid N) (σ : Config (Grid N)) : |F x σ| ≤ |multiplierMax F σ| :=
    (le_sup' (fun y => |F y σ|) (mem_univ x)).trans (le_abs_self _)
  have hi (p) : gibbsLp k β m p (multiplierMax F) ≤ multiplierSize k β m P F L p :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (gibbsLp_nonneg _ _ _ _ _))
  refine ⟨fun x => ?_,fun x => ?_,fun z hz x => ?_⟩
  · apply (rms_mono (k.gibbs_nonneg _ _) (h x)).trans
    rw [← gibbsLp_two]
    exact (hi 2).trans h2
  · apply le_trans _ (pow_le_pow_left₀ (gibbsLp_nonneg _ _ _ _ _) ((hi 4).trans h4) 2)
    rw [gibbsLp_four]
    apply rms_mono (k.gibbs_nonneg _ _)
    intro σ
    rw [abs_pow,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h _ _) _
  have hb : L^2*gibbsLp k β m 2 (exchangeMax F P) ≤ a :=
    (le_add_of_nonneg_left (gibbsLp_nonneg _ _ _ _ _)).trans h2
  rw [← div_eq_mul_inv,le_div_iff₀' (by positivity),← gibbsLp_two]
  apply le_trans _ hb
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [gibbsLp_two,gibbsLp_two]
  apply rms_mono (k.gibbs_nonneg _ _)
  intro σ
  rw [abs_sub_comm]
  apply le_trans _ (le_abs_self _)
  apply le_trans _ (le_sup' _ (mem_univ (x,z)))
  rw [if_pos hz]

end Kawasaki

