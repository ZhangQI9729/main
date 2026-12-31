import Kawasaki.PowerIdentity

/-! Bound the integrated jump remainder by the actual predictable
quadratic variation and the order-p jump term, path by path. -/
open MeasureTheory Real Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F : Marked Ω I}
    {a b C p t : ℝ}

def powerMark (p : ℝ) (F : Marked Ω I) : Marked Ω I := fun r w i => |F r w i|^p

omit [Fintype I] in
theorem MarkBound.power (hb : MarkBound F C) (hp : 0 ≤ p) :
    MarkBound (powerMark p F) (C^p) :=
  fun r w i => (abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)).le.trans
    (rpow_le_rpow (abs_nonneg _) (hb r w i) hp)

omit [Fintype I] in
theorem PredictableMark.power {𝓕 : Filtration ℝ m}
    (hf : PredictableMark 𝓕 a F) (p : ℝ) :
    PredictableMark 𝓕 a (powerMark p F) :=
  fun i => (hf i).comp (continuous_id.abs.measurable.pow_const p)

def variation (J : JumpSystem S B) (X : ℝ → Ω → S) (label : S → S → I) (F : Marked Ω I) :=
  J.compensating X label (fun t w i => F t w i ^ 2)

theorem variation_nonneg (J : JumpSystem S B) (X : ℝ → Ω → S) (label : S → S → I)
    (F : Marked Ω I) (a b : ℝ) (w : Ω) : 0 ≤ J.variation X label F a b w :=
  integral_nonneg fun r => sum_nonneg fun i _ =>
    mul_nonneg (intensity_nonneg label J (X r w) i) (sq_nonneg _)

theorem charge_taylor (J : JumpSystem S B) (label : S → S → I) (x : S)
    (hp : 2 ≤ p) {z M : ℝ} (hz : |z| ≤ M) (v : I → ℝ) :
    J.charge label x (fun i => powerError p z (v i)) ≤
      taylorCost p * (M^(p-2) * J.charge label x (fun i => (v i)^2) +
        J.charge label x (fun i => |v i|^p)) := by
  unfold charge
  rw [mul_sum,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  have ht := (le_abs_self _).trans (power_taylor hp z (v i))
  have hm := mul_le_mul_of_nonneg_right
    (rpow_le_rpow (abs_nonneg _) hz (sub_nonneg.mpr hp)) (sq_nonneg (v i))
  apply (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl)
    (taylorCost_pos hp).le)) (intensity_nonneg label J x i)).trans
  exact le_of_eq (by ring)

namespace Chain
variable [IsProbabilityMeasure μ]
    (h : Chain ℓ μ X) (label : S → S → I)
    (hf : PredictableMark h.past a F) (hc : 0 ≤ C) (hb : MarkBound F C)
include hf hc hb

theorem leftComp_le_peak (ht : t ∈ Set.Ioc a b) (w : Ω) :
    |h.leftComp label F a t w| ≤ peak (h.compensated label F a) a b w := by
  apply le_of_tendsto (h.compensated_left label hf hb.localEnvelope t w).abs
  filter_upwards [Ioo_mem_nhdsLT ht.1] with r hr
  exact (h.comp_regular label hc hb hf b).le_peak ⟨hr.1.le,hr.2.le.trans ht.2⟩ w

theorem power_path (hp : 2 ≤ p) (w : Ω)
    (hi : IntegrableOn (fun r => J.charge label (X r w)
      (remainderMark p (h.leftComp label F a) F r w)) (Set.Ioc a b)) :
    J.compensating X label (remainderMark p (h.leftComp label F a) F) a b w ≤
      taylorCost p * (peak (h.compensated label F a) a b w ^ (p-2) *
        J.variation X label F a b w + J.compensating X label (powerMark p F) a b w) := by
  have h1 : 0 ≤ p := by linarith
  have hv := h.charge_integrable label hf.square hb.square.envelope (le_refl a) w (b := b)
  have hj := h.charge_integrable label (hf.power p) (hb.power h1).envelope (le_refl a) w (b := b)
  let P := peak (h.compensated label F a) a b w ^ (p-2)
  unfold variation compensating
  rw [← integral_const_mul,← integral_add (hv.const_mul P) hj,← integral_const_mul]
  apply integral_mono_ae hi (((hv.const_mul P).add hj).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact charge_taylor J label (X r w) hp (h.leftComp_le_peak label hf hc hb hr w) (F r w)

end Chain
end Kawasaki.JumpSystem

