import Kawasaki.WeightedPower
import Kawasaki.SupZ

/-! A deterministic integrable time weight and a bounded random multiplier.
Only the one-time moments of the multiplier enter the resulting constant. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
variable {Ω : Type} [MeasurableSpace Ω] {T t a b : ℝ} {f g : ℝ → ℝ}
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {τ : Measure ℝ} [SigmaFinite τ]
    {C L U q : ℝ} {p : ℕ} {W : ℝ → ℝ} {F : Ω → ℝ → ℝ} {J : Ω → ℝ}

theorem weighted_bound (hi : Integrable W τ) (hw : ∀ t, 0 ≤ W t)
    (hC : 0 < C) (hb : (∫ t, W t ∂τ) ≤ C)
    (hm : Measurable (Function.uncurry F)) (hn : ∀ w t, 0 ≤ F w t)
    (hl : ∀ w t, F w t ≤ L) (hu : 0 ≤ U)
    (he : ∀ t, (∫ w, F w t ^ p ∂μ) ≤ U^p)
    (hj : Measurable J) (hk : ∀ᵐ w ∂μ, ‖J w‖ ≤ ∫ t, W t*F w t ∂τ)
    (hq : 0 < q) (hp : q ≤ p) :
    AllLp μ J ∧ lpNorm J (ENNReal.ofReal q) μ ≤ C*U := by
  have hL : 0 ≤ L := by
    obtain ⟨w,hw⟩ := (Eventually.of_forall (f := ae μ) fun w => hl w 0).exists
    exact (hn w 0).trans hw
  have h1 w : Integrable (fun t => W t*F w t) τ :=
    hi.mul_bdd hm.of_uncurry_left.aestronglyMeasurable (c := L)
      (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (hn w t)]; exact hl _ _)
  have ha : AllLp μ J := by
    intro r _
    refine (memLp_const (C*L)).of_le_mul hj.aestronglyMeasurable (c := 1) ?_
    filter_upwards [hk] with w h
    rw [_root_.one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ C*L)]
    refine h.trans ((integral_mono (h1 w) (hi.mul_const L)
      (fun t => mul_le_mul_of_nonneg_left (hl w t) (hw t))).trans ?_)
    rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hb hL
  refine ⟨ha,lower_lp ha (by positivity) hq hp ?_⟩
  let G w t := W t * F w t^p
  have hG : Integrable (Function.uncurry G) (μ.prod τ) :=
    (hi.comp_snd μ).mul_bdd (hm.pow_const p).aestronglyMeasurable (c := L^p)
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (pow_nonneg (hn z.1 z.2) _)]
        exact pow_le_pow_left₀ (hn _ _) (hl _ _) _)
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (show 0 < p by exact_mod_cast (hq.trans_le hp))
  have hj' : (∫ w, ‖J w‖^p ∂μ) ≤ (∫ w, C^((p:ℝ)-1) * ∫ t, G w t ∂τ ∂μ) := by
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
      (hG.integral_prod_left.const_mul _)
    filter_upwards [hk,hG.prod_right_ae] with w hh hg
    apply (pow_le_pow_left₀ (norm_nonneg _) hh p).trans
    have hw' := weighted_power hp' hC hw (hn w) hi hb (h1 w)
      (by simpa only [rpow_natCast] using (show Integrable (fun t => W t * F w t^p) τ from hg))
    simpa only [rpow_natCast] using hw'
  apply hj'.trans
  rw [integral_const_mul,integral_integral_swap hG,mul_pow]
  calc
    _ ≤ C^((p:ℝ)-1) * ∫ t, W t*U^p ∂τ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply integral_mono hG.integral_prod_right (hi.mul_const _)
      intro t
      simp only [G,Function.uncurry,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (he t) (hw _)
    _ ≤ _ := by
      rw [integral_mul_const]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (pow_nonneg hu p))
        (by positivity : 0 ≤ C^((p:ℝ)-1))).trans_eq ?_
      rw [← mul_assoc,power_times_self hC.le hp',rpow_natCast]

end Kawasaki.Auxiliary
