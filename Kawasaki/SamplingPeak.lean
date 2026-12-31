import Kawasaki.SampledIncrement

/-! Maximal norm of the continuous trigonometric extension. Both
the time and space suprema are genuine suprema. -/
open MeasureTheory Filter Finset Real
noncomputable section
namespace Kawasaki
open JumpSystem

def meshCost (T u p B n D : ℝ) := (T+1)/u * (2^p * (B + sampleCost p n D))

theorem sampleCost_nonneg {p n D : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ D) : 0 ≤ sampleCost p n D := by
  unfold sampleCost
  positivity

namespace JumpSystem.Chain
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    {p T u C D n : ℝ} {M l : ℕ}
    (h : Chain ℓ μ X) [IsProbabilityMeasure μ] {Y : S → C(Torus,ℂ)}
include h

theorem sampling_peak (hT : 0 ≤ T) (hp : 0 < p) (hu : 0 < u) (hu' : u ≤ 1)
    (hs : SamplingAt l) (he : ∀ σ, covers (freqBox M) (fourierT (Y σ)))
    (hn : (Fintype.card (Grid (sampleSize l M)) : ℝ) ≤ n)
    (hc : 0 ≤ C) (hb : ∀ t, (∫ w, ‖Y (X t w)‖^p ∂μ) ≤ C) (hd : 0 ≤ D)
    (hi : ∀ t, ∀ c : ℂ, ‖c‖ ≤ 1 → ∀ v,
      (∫ w, peak (increment X (component Y c v) t) t (t+u) w ^ p ∂μ) ≤ D) :
    (∫ w, peak (fun t w => ‖Y (X t w)‖) 0 T w ^ p ∂μ) ≤ meshCost T u p C n D := by
  have hn' := sampleCost_nonneg (p := p) ((Nat.cast_nonneg _).trans hn) hd
  apply h.slot_moment (fun x => ‖Y x‖) hT hp hu hu' (by positivity)
  intro a
  obtain ⟨Z,hz,hZ,he'⟩ := h.sampled_moment hp (le_add_of_nonneg_right hu.le) (hi a) hs he
  have ht : Integrable (fun w => ‖Y (X a w)‖^p) μ := h.integrable_eval a (fun σ => ‖Y σ‖^p)
  refine ⟨fun w => 2^p * (‖Y (X a w)‖^p + Z w), (ht.add hz).const_mul _,?_,?_⟩
  · rw [integral_const_mul,integral_add ht hz]
    apply mul_le_mul_of_nonneg_left (add_le_add (hb a) (hZ.trans ?_)) (by positivity)
    unfold sampleCost
    gcongr
  intro w t ht
  rw [abs_of_nonneg (norm_nonneg _)]
  refine le_trans (rpow_le_rpow (norm_nonneg _) (norm_le_norm_sub_add _ (Y (X a w))) hp.le)
    ((sum_power_bound (norm_nonneg _) (norm_nonneg _) hp.le).trans ?_)
  rw [add_comm]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (he' w t ht)) (by positivity)

end JumpSystem.Chain
end Kawasaki
