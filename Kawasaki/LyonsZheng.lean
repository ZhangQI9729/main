import Kawasaki.HeatMaximal
import Kawasaki.PeakDynkin

/-! §6 l:forward-backward, e:lz. Use the almost sure identity only
at each deterministic time, then pass through the countable watch set. -/
open MeasureTheory Filter Finset Real
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    {p : S → ℝ} {a T r V U : ℝ}

def increment (X : ℝ → Ω → S) (f : S → ℝ) (a t : ℝ) (w : Ω) := f (X t w)-f (X a w)

def lzCost (r : ℝ) := 2^r * (2*maximalCost r)

namespace Chain
variable (h : Chain ℓ μ X) (f : S → ℝ)
include h

theorem increment_regular (a T : ℝ) : RegularOn (increment X f a) a T := by
  refine ⟨fun w r _ => (h.right_eval f r w).sub continuousWithinAt_const,fun w =>
    ⟨2*‖f‖,fun t _ => ?_⟩⟩
  rw [increment,← norm_eq_abs,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))

theorem increment_peak_meas (ha : a ≤ T) : Measurable (peak (increment X f a) a T) :=
  (h.increment_regular f _ _).measurable ha fun t _ =>
    (h.measurable_eval t f).sub (h.measurable_eval a f)

theorem increment_peak_int [IsProbabilityMeasure μ] (ha : a ≤ T) (hr : 0 ≤ r) :
    Integrable (fun w => peak (increment X f a) a T w ^ r) μ := by
  have hu := h.increment_regular f a T
  refine Integrable.of_bound ((h.increment_peak_meas f ha).pow_const r).aestronglyMeasurable
    ((2*‖f‖)^r) (Eventually.of_forall fun w => ?_)
  rw [norm_eq_abs,abs_of_nonneg (rpow_nonneg (hu.nonneg ha w) _)]
  apply rpow_le_rpow (hu.nonneg ha w) _ hr
  apply peak_le ha
  intro t _
  rw [increment,← norm_eq_abs,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))

omit h in
theorem dynkin_peak_int [IsProbabilityMeasure μ] [Nonempty S] (h : Chain ℓ μ X)
    (hr : ℓ.Runs a) (ha : a ≤ T) (hp : 2 ≤ r) :
    Integrable (fun w => peak (J.dynkin X f a) a T w ^ r) μ := by
  rw [← h.as_mark f]
  exact (h.peak_doob Prod.mk (diffMark_pred _ _ _) (by positivity) (diffMark_bound f) hr ha hp).1

end Chain
namespace Chain
variable [IsProbabilityMeasure μ] [Nonempty S] {hsym : J.Symmetric p}
    {hp : ∀ x, 0 ≤ p x} {h1 : ∑ x, p x = 1}
    (h : Chain (stationary hsym hp h1) μ X) (f : S → ℝ)
include h

theorem increment_peak (ha : a ≤ T) :
    ∀ᵐ w ∂μ, peak (increment X f a) a T w ≤
      peak (J.dynkin X f a) a T w + peak (J.dynkin (h.rev T) f 0) 0 (T-a) w := by
  have hF := h.dynkin_regular f a T
  have hB := (h.reverse T).dynkin_regular f 0 (T-a)
  apply (h.increment_regular f a T).ae_peak_le ha
  intro t ht
  filter_upwards [h.forward_backward T a t ht.1 ht.2 f] with w he
  have hf := hF.le_peak ht w
  have hg := hB.le_peak (Set.right_mem_Icc.mpr (sub_nonneg.mpr ha)) w
  have hj := hB.le_peak ⟨sub_nonneg.mpr ht.2,sub_le_sub_left ht.1 T⟩ w
  rw [increment,abs_le]
  constructor <;> linarith [he.2,(abs_le.mp hf).1,(abs_le.mp hf).2,(abs_le.mp hg).1,
    (abs_le.mp hg).2,(abs_le.mp hj).1,(abs_le.mp hj).2,hF.nonneg ha w]

theorem lyons_zheng (ha : a ≤ T) (hr : 2 ≤ r) (hv : 0 ≤ V) (hu : 0 ≤ U)
    (he : ∀ᵐ w ∂μ, ∀ t, J.bracket f f (X t w) ≤ V ∧
      ∀ z, |f (J.dest (X t w) z) - f (X t w)| ≤ U)
    (he' : ∀ᵐ w ∂μ, ∀ t, J.bracket f f (h.leftState t w) ≤ V ∧
      ∀ z, |f (J.dest (h.leftState t w) z) - f (h.leftState t w)| ≤ U) :
    (∫ w, peak (increment X f a) a T w ^ r ∂μ) ≤
      lzCost r * (((T-a)*V)^(r/2) + (T-a)*V*U^(r-2)) := by
  have ht := sub_nonneg.mpr ha
  have h0 : 0 ≤ r := by linarith
  have hs := h.reverse T
  have hf := h.martmax f (fun _ _ => rfl) ha hr hv hu (he.mono fun _ hw t _ => hw t)
  have hg := hs.martmax f (fun _ _ => rfl) ht hr hv hu (he'.mono fun _ hw t _ => hw (T-t))
  rw [sub_zero] at hg
  have hi := h.dynkin_peak_int f (fun _ _ => rfl) ha hr
  have hj := hs.dynkin_peak_int f (fun _ _ => rfl) ht hr
  refine le_trans (integral_mono_ae (h.increment_peak_int f ha h0)
    ((hi.add hj).const_mul ((2:ℝ)^r)) ?_) ?_
  · filter_upwards [h.increment_peak f ha] with w hw
    exact (rpow_le_rpow ((h.increment_regular f a T).nonneg ha _) hw h0).trans
      (sum_power_bound ((h.dynkin_regular f a T).nonneg ha _)
        ((hs.dynkin_regular f 0 (T-a)).nonneg ht _) h0)
  rw [integral_const_mul,integral_add' hi hj,lzCost,mul_assoc,mul_assoc,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hf hg) (by positivity)

end Chain
end Kawasaki.JumpSystem

