import Kawasaki.OccupationPeak
import Kawasaki.Resolvent

/-! §5, e:kv. A maximal inequality for the actual accelerated
heat-bath dynamics on a fixed sector, without a centering condition. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki
open JumpSystem

theorem peak_sub_sq {Ω : Type*} {F G H : ℝ → Ω → ℝ} {a T : ℝ} (ha : a ≤ T)
    (hF : RegularOn F a T) (hG : RegularOn G a T) (hH : RegularOn H a T)
    (he : ∀ r ∈ Set.Icc a T, ∀ w, F r w = G r w-H r w) (w : Ω) :
    peak F a T w ^ 2 ≤ 2 * (peak G a T w ^ 2 + peak H a T w ^ 2) := by
  apply peak_sq_le hF ha
  intro t ht
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hG.le_peak ht w) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (hH.le_peak ht w) 2
  rw [sq_abs] at h1 h2
  rw [he t ht w]
  linarith [sq_nonneg (G t w + H t w)]

namespace Kac
variable {I B Ω : Type} [Fintype I] [DecidableEq I] [Fintype B]
    {k : Kac I} {β : ℝ} {e : B → I × I} {α : ℝ} {hα : 0 < α} {m : ℤ}
    {hm : |m| ≤ (Fintype.card I : ℤ)} {hp : m ≡ (Fintype.card I : ℤ) [ZMOD 2]}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config I} {a T : ℝ}

theorem kipnis_varadhan (h : Chain (k.heatStationary β e hα m hm hp) μ X)
    (ha : a ≤ T) (F : Config I → ℝ) :
    (∫ w, peak (occupation X F a) a T w ^ 2 ∂μ) ≤
      (2*(T-a)^2 + 256*(T-a)) * k.resNorm β m e α F ^ 2 := by
  let g := k.resolvent β e α hα F
  let Lg := k.generator β e α g
  have hF : F = fun σ => g σ - Lg σ := (k.shift_resolvent β e α hα F).symm
  have he (r : ℝ) (_ : r ∈ Set.Icc a T) (w : Ω) :
      occupation X F a r w = occupation X g a r w - occupation X Lg a r w := by
    conv_lhs => rw [hF]
    exact intervalIntegral.integral_sub (h.time_integrable g a r w) (h.time_integrable Lg a r w)
  have hi := (h.peak_occupation_lp g ha).integrable_sq
  have hj := (h.peak_occupation_lp Lg ha).integrable_sq
  have h0 := integral_mono (h.peak_occupation_lp F ha).integrable_sq
    ((hi.add hj).const_mul 2) (peak_sub_sq ha (h.occupation_regular _ _ _)
      (h.occupation_regular _ _ _) (h.occupation_regular _ _ _) he)
  rw [integral_const_mul,integral_add' hi hj] at h0
  have hg : (∫ w, peak (occupation X g a) a T w ^ 2 ∂μ) ≤ (T-a)^2 * k.pair β m g g := by
    rw [k.pair_sq]
    exact h.peak_occupation g ha
  have hL : (∫ w, peak (occupation X Lg a) a T w ^ 2 ∂μ) ≤ 128*(T-a)*k.form β m e α g := by
    have hh := h.peak_generator g ha
    rw [heatSystem_L] at hh
    exact hh
  have hen : k.pair β m g g + k.form β m e α g = k.resNorm β m e α F ^ 2 :=
    k.resolvent_energy _ _ _ _ hα F
  rw [← hen]
  linarith [mul_nonneg (sub_nonneg.mpr ha) (k.pair_nonneg β m g),
    mul_nonneg (sq_nonneg (T-a)) (k.form_nonneg β m e α hα.le g)]

end Kac
end Kawasaki
