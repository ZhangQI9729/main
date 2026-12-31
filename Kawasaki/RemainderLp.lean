import Kawasaki.NoiseStableUniform

/-! The Lᵖ form of l:criticalreg, simultaneously for all deterministic times. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.RadialProfile
open Auxiliary Refresh JumpSystem
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β : ℕ → ℝ} {a d g A R M : ℝ} {F : Plane → ℝ} {m : ℕ → ℤ}
  (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
  (ha : 0 < a) (hg : 0 < g) (hd : 0 < d)
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ)}
    {hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]}
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d (1/2)) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n)))
      ((K n).counterterm d (1/2)) A)
    (hx : ∀ n, Chain ((K n).auxStationary (β n) (fluct_pos hd (1/2) (size n)).le
      (m n) (hv n) (hp n)) (μ n) (X n))
include h hf hn ha hg hd hm hk hβ hx

theorem critical_sobolev {ρ : Plane → ℝ} (H : Cutoff ρ) {r : ℝ} (hr : 1 ≤ r) :
    let V n t w := √(gridHSq (3/2) (cx (criticalY (K n) (β n) d (X n) t w)))
    let valid n := Stable (K n) (fluctScale d (1/2) (mesh (size n))) 1
    (∀ᶠ n in atTop, valid n) ∧
      ∃ C, 0 < C ∧ ∀ n, valid n → ∀ t, AllLp (μ n) (V n t) ∧
        lpNorm (V n t) (ENNReal.ofReal r) (μ n) ≤ C := by
  intro V valid
  obtain ⟨he,C,hC,hl⟩ := h.critical_remainder hf hn ha hg hd hm hk hβ hx H even_two le_rfl hr
  have hr' := zero_lt_one.trans_le hr
  refine ⟨he,C^r⁻¹,by positivity,fun n hs t => ?_⟩
  let G := fun w : State (size n) => √(gridHSq (3/2) (cx w.2))
  have hG : Continuous G := by
    apply Continuous.sqrt
    simp only [sob_hat]
    exact continuous_finset_sum _ fun i _ => continuous_const.mul
      (((hat_smooth _ i).continuous.comp continuous_snd).norm.pow 2)
  have hv : AllLp (μ n) (V n t) :=
    observed_mem (hx n) hs (amplitude d (1/2) (mesh (size n))) t hG
  refine ⟨hv,?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hr').ne'
    ENNReal.ofReal_ne_top (hv (ENNReal.ofReal r) ENNReal.ofReal_ne_top).aestronglyMeasurable,
    ENNReal.toReal_ofReal hr'.le]
  apply rpow_le_rpow (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _) _ (by positivity)
  simp only [V,norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  exact (hl n hs t).2.2.2

end Kawasaki.RadialProfile

