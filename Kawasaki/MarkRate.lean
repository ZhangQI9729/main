import Kawasaki.MarkMaximal

/-! Deterministic bounds for the intensities may be imposed only
on configurations visited almost surely. -/
open MeasureTheory Real Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F : Marked Ω I}
    {a b C V U p : ℝ}

def maximalCost (p : ℝ) := max (2*(2*jumpCost p)^(p/2)) (2*jumpCost p)

theorem maximalCost_pos (hp : 2 ≤ p) : 0 < maximalCost p :=
  lt_max_of_lt_right (mul_pos (by norm_num) (jumpCost_pos hp))

theorem compensating_upper (J : JumpSystem S B) (X : ℝ → Ω → S) (label : S → S → I)
    (hab : a ≤ b) (w : Ω) (hi : IntegrableOn (fun t => J.charge label (X t w) (F t w)) (Set.Ioc a b))
    (he : ∀ t ∈ Set.Ioc a b, J.charge label (X t w) (F t w) ≤ V) :
    J.compensating X label F a b w ≤ (b-a)*V := by
  have hh := integral_mono_ae hi (integrable_const V)
    ((ae_restrict_mem measurableSet_Ioc).mono he)
  rwa [← intervalIntegral.integral_of_le hab (f := fun _ => V),intervalIntegral.integral_const,
    smul_eq_mul] at hh

namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)
    [Nonempty S] [IsProbabilityMeasure μ]
    (hf : PredictableMark h.past a F) (hc : 0 ≤ C) (hb : MarkBound F C) (hr : ℓ.Runs a)
    (hab : a ≤ b) (hp : 2 ≤ p)
include hf hc hb hr hab hp

theorem mark_maximal_rate (hv : 0 ≤ V) (hu : 0 ≤ U)
    (he : ∀ᵐ w ∂μ, ∀ t ∈ Set.Ioc a b,
      J.charge label (X t w) (fun i => F t w i ^ 2) ≤ V ∧
      J.charge label (X t w) (fun i => |F t w i|^p) ≤ V * U^(p-2)) :
    (∫ w, peak (h.compensated label F a) a b w ^ p ∂μ) ≤
      maximalCost p * (((b-a)*V)^(p/2) + (b-a)*V*U^(p-2)) := by
  have h0 : 0 ≤ p := by linarith
  have h1 := h.variation_integrable label hf hb hr hab (by positivity : 0 ≤ p/2)
  have h2 := (h.mark_compensation label (hf.power p) (hb.power h0).envelope le_rfl hr hab).2.1
  have hV : (∫ w, J.variation X label F a b w ^ (p/2) ∂μ) ≤ ((b-a)*V)^(p/2) := by
    have hle : ∀ᵐ w ∂μ, J.variation X label F a b w ^ (p/2) ≤ ((b-a)*V)^(p/2) := by
      filter_upwards [he] with w hw
      exact rpow_le_rpow (variation_nonneg _ _ _ _ _ _ _)
        (J.compensating_upper X label hab w
          (h.charge_integrable label hf.square hb.square.envelope le_rfl w)
          (fun t ht => (hw t ht).1)) (by positivity)
    simpa using integral_mono_ae h1 (integrable_const _) hle
  have hU : (∫ w, J.compensating X label (powerMark p F) a b w ∂μ) ≤ (b-a)*V*U^(p-2) := by
    rw [mul_assoc]
    have hle : ∀ᵐ w ∂μ, J.compensating X label (powerMark p F) a b w ≤ (b-a)*(V*U^(p-2)) := by
      filter_upwards [he] with w hw
      exact J.compensating_upper X label hab w
        (h.charge_integrable label (hf.power p) (hb.power h0).envelope le_rfl w)
        (fun t ht => (hw t ht).2)
    simpa using integral_mono_ae h2 (integrable_const _) hle
  have hm := jumpCost_pos hp
  have ht := sub_nonneg.mpr hab
  apply (h.mark_maximal label hf hc hb hr hab hp).trans
  rw [mul_add]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left hV (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (mul_le_mul_of_nonneg_left hU (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Chain
end Kawasaki.JumpSystem

