import Kawasaki.JumpMoment

/-! Inequality (jumpbdg), in norm form, including p = 2.
The numerical constant depends on p alone. -/
open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ}

def pSize (μ : Measure Ω) (p : ℝ) (f : Ω → ℝ) := (∫ w, |f w|^p ∂μ)^p⁻¹

theorem nonneg_size {f : Ω → ℝ} (hp : 0 < p) (hn : ∀ᵐ w ∂μ, 0 ≤ f w)
    (hi : Integrable (fun w => f w ^ p) μ) :
    MemLp f (ENNReal.ofReal p) μ ∧ pSize μ p f = (∫ w, f w ^ p ∂μ)^p⁻¹ := by
  have he : (fun w => |f w|^p) =ᵐ[μ] fun w => f w^p :=
    hn.mono fun w hw => by simp only [abs_of_nonneg hw]
  have hm : AEStronglyMeasurable f μ := by
    apply ((hi.aestronglyMeasurable.aemeasurable.pow_const p⁻¹).aestronglyMeasurable).congr
    filter_upwards [hn] with w hw
    exact rpow_rpow_inv hw hp.ne'
  refine ⟨(integrable_norm_rpow_iff hm (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top).mp ?_,by rw [pSize,integral_congr_ae he]⟩
  simp only [ENNReal.toReal_ofReal hp.le,norm_eq_abs]
  exact hi.congr he.symm

namespace JumpSystem
variable {S B I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {X : ℝ → Ω → S} {F : Marked Ω I}
    {a b L : ℝ} [MeasurableSpace I] [MeasurableSingletonClass I]

def markSize (μ : Measure Ω) (a : ℝ) (F : Marked Ω I) (p : ℝ) (d : I × ℝ) :=
  pSize μ p (fun w => markValue a F w d)

omit [MeasurableSingletonClass I] [Fintype I] in
theorem mixed_root (μ : Measure Ω) (a b L : ℝ) (F : Marked Ω I) (hp : 2 ≤ p) :
    (mixedCost μ a b L F p)^p⁻¹ ≤ (maximalCost p)^p⁻¹ *
      (√(∫ d, markSize μ a F p d ^ 2 ∂control I a b L) +
      (∫ d, markSize μ a F p d ^ p ∂control I a b L)^p⁻¹) := by
  have hp0 : 0 < p := by linarith
  have hz (d) : 0 ≤ markMoment μ a F p d := integral_nonneg fun w => by positivity
  have h1 (d) : markSize μ a F p d ^ 2 = markMoment μ a F p d ^ (2/p) := by
    change (markMoment μ a F p d ^ p⁻¹) ^ 2 = _
    rw [← rpow_mul_natCast (hz d),Nat.cast_ofNat,div_eq_mul_inv,mul_comm]
  have h2 (d) : markSize μ a F p d ^ p = markMoment μ a F p d :=
    rpow_inv_rpow (hz d) hp0.ne'
  have ha : 0 ≤ ∫ d, markMoment μ a F p d ^ (2/p) ∂control I a b L :=
    integral_nonneg fun d => rpow_nonneg (hz d) _
  have hb : 0 ≤ ∫ d, markMoment μ a F p d ∂control I a b L := integral_nonneg hz
  simp only [h1,h2,mixedCost,sqrt_eq_rpow]
  rw [mul_rpow (maximalCost_pos hp).le (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by have := maximalCost_pos hp; positivity)
  apply (rpow_add_le_add_rpow (by positivity) hb (by positivity : 0 ≤ p⁻¹)
    (inv_le_one_of_one_le₀ (by linarith))).trans
  rw [← rpow_mul ha,show p/2*p⁻¹ = 1/2 by field_simp]

namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I) [Nonempty S] [IsProbabilityMeasure μ]

theorem jump_bdg (hf : PredictableMark h.past a F) (hab : a ≤ b)
    (hr : ℓ.Runs a) (hp : 2 ≤ p) (hL : 0 < L)
    (hd : J.Dominates X μ label a b L) (he : MarkLp μ a b L F p) :
    MemLp (peak (h.compensated label F a) a b) (ENNReal.ofReal p) μ ∧
    pSize μ p (peak (h.compensated label F a) a b) ≤ (maximalCost p)^p⁻¹ *
      (√(∫ d, markSize μ a F p d ^ 2 ∂control I a b L) +
      (∫ d, markSize μ a F p d ^ p ∂control I a b L)^p⁻¹) := by
  have hp0 : 0 < p := by linarith
  have hn : ∀ᵐ w ∂μ, 0 ≤ peak (h.compensated label F a) a b w := by
    filter_upwards [he.sections hp hf hL] with w hw
    exact ge_of_tendsto' (h.stop_peak label hf hab w hw) fun n =>
      (h.comp_regular label (Nat.cast_nonneg n) (stopMark_bound n F) (hf.stop n) b).nonneg hab w
  obtain ⟨hi,hu⟩ := h.jump_moment label hf hab hr hp hL hd he
  obtain ⟨hl,hs⟩ := nonneg_size hp0 hn hi
  refine ⟨hl,hs.le.trans ?_⟩
  exact (rpow_le_rpow (integral_nonneg_of_ae (hn.mono fun _ hw => rpow_nonneg hw _))
    hu (by positivity : 0 ≤ p⁻¹)).trans (mixed_root μ a b L F hp)

end Chain
end JumpSystem
end Kawasaki
