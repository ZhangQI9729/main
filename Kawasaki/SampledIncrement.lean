import Kawasaki.SlotMoment
import Kawasaki.BlockBounds

/-! Control slot increments of a complex trigonometric polynomial
by the scalar Lyons--Zheng bounds at the sampling points. -/
open MeasureTheory Filter Finset Real
noncomputable section
namespace Kawasaki
open JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    {p a b D : ℝ} {M l : ℕ}

def component (Y : S → C(Torus,ℂ)) (c : ℂ) (v : Torus) (σ : S) := (c * Y σ v).re

def sampleCost (p n D : ℝ) := 2^p * (n * (2^p*(D+D)))

namespace JumpSystem.Chain
variable (h : Chain ℓ μ X) [IsProbabilityMeasure μ]
    {Y : S → C(Torus,ℂ)} (hp : 0 < p) (hab : a ≤ b)
    (hd : ∀ c : ℂ, ‖c‖ ≤ 1 → ∀ v, (∫ w, peak (increment X (component Y c v) a) a b w ^ p ∂μ) ≤ D)
include h hp hab hd

theorem component_moment (v : Torus) :
    ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∫ w, Z w ∂μ) ≤ 2^p*(D+D) ∧
      ∀ w, ∀ t ∈ Set.Icc a b, ‖(Y (X t w) - Y (X a w)) v‖^p ≤ Z w := by
  let A (c : ℂ) := peak (increment X (component Y c v) a) a b
  have hi (c : ℂ) : Integrable (fun w => A c w ^ p) μ := h.increment_peak_int _ hab hp.le
  have hn (c : ℂ) (w) : 0 ≤ A c w := (h.increment_regular _ _ _).nonneg hab w
  refine ⟨fun w => 2^p * (A 1 w ^ p + A (-Complex.I) w ^ p),
    ((hi 1).add (hi _)).const_mul _,?_,?_⟩
  · rw [integral_const_mul,integral_add (hi _) (hi _)]
    exact mul_le_mul_of_nonneg_left (add_le_add (hd 1 (by simp) v)
      (hd (-Complex.I) (by simp) v)) (by positivity)
  intro w t ht
  have he (c : ℂ) : |component Y c v (X t w) - component Y c v (X a w)| ≤ A c w :=
    (h.increment_regular _ _ _).le_peak ht w
  apply le_trans _ (sum_power_bound (hn 1 w) (hn (-Complex.I) w) hp.le)
  apply rpow_le_rpow (norm_nonneg _) _ hp.le
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simpa only [ContinuousMap.sub_apply,Complex.sub_re,Complex.sub_im,component,one_mul,
    Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,neg_zero,zero_mul,
    neg_one_mul,zero_sub,neg_neg] using add_le_add (he 1) (he (-Complex.I))

theorem sampled_moment (hs : SamplingAt l) (he : ∀ σ, covers (freqBox M) (fourierT (Y σ))) :
    ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∫ w, Z w ∂μ) ≤
      sampleCost p (Fintype.card (Grid (sampleSize l M))) D ∧
      ∀ w, ∀ t ∈ Set.Icc a b, ‖Y (X t w) - Y (X a w)‖^p ≤ Z w := by
  choose Z hi hu hz using h.component_moment hp hab hd
  let U := Grid (sampleSize l M)
  refine ⟨fun w => 2^p * ∑ x : U, Z (gridPoint x) w,
    (integrable_finset_sum _ fun x _ => hi (gridPoint x)).const_mul _,?_,?_⟩
  · rw [integral_const_mul,integral_finset_sum _ (fun x _ => hi (gridPoint x)),sampleCost]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sum_le_sum fun x _ => hu (gridPoint x)).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])
  intro w t ht
  have hf : covers (freqBox M) (fourierT (Y (X t w) - Y (X a w))) := by
    intro k hk
    rw [fourierT_sub,he _ k hk,he _ k hk,sub_self]
  exact (hs.power hf hp).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun x _ => hz (gridPoint x) w t ht) (by positivity))

end JumpSystem.Chain
end Kawasaki
