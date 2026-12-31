import Kawasaki.PeakDynkin

/-! Time-integral estimates with or without applying the generator. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki

theorem peak_sq_le {Ω : Type*} {M : ℝ → Ω → ℝ} {a T : ℝ}
    (hr : RegularOn M a T) (ha : a ≤ T) {w : Ω} {C : ℝ}
    (hb : ∀ t ∈ Set.Icc a T, M t w ^ 2 ≤ C) : peak M a T w ^ 2 ≤ C := by
  have hc := (sq_nonneg _).trans (hb _ (Set.left_mem_Icc.mpr ha))
  rw [← Real.le_sqrt (hr.nonneg ha w) hc]
  exact peak_le ha fun t ht => Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hb t ht)

namespace JumpSystem.Chain
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    {p : S → ℝ} {a T : ℝ}

theorem occupation_cauchy (h : Chain ℓ μ X) (f : S → ℝ) (ha : a ≤ T) (w : Ω) :
    peak (occupation X f a) a T w ^ 2 ≤ (T-a)*occupation X (fun x => f x^2) a T w := by
  apply peak_sq_le (h.occupation_regular _ _ _) ha
  intro t ht
  rcases ha.eq_or_lt with rfl | hat
  · rw [le_antisymm ht.2 ht.1]; simp [occupation]
  let U := occupation X f a t w
  let c := U / (T-a)
  let g x := f x ^ 2
  have hc := intervalIntegral.integral_mono_on ht.1
    ((h.time_integrable f a t w).const_mul (2*c))
    ((h.time_integrable g a t w).add (intervalIntegrable_const (c := c^2)))
    (fun r _ => by dsimp only [g]; nlinarith [sq_nonneg (f (X r w) - c)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (h.time_integrable g a t w)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul] at hc
  change 2*c*U ≤ occupation X g a t w + (t-a)*c^2 at hc
  have hg : 0 ≤ occupation X g t T w :=
    intervalIntegral.integral_nonneg ht.2 fun _ _ => sq_nonneg _
  have hu : 2*c*U ≤ occupation X g a T w + (T-a)*c^2 := by
    rw [← h.occupation_add g a t T w]
    exact hc.trans (add_le_add (le_add_of_nonneg_right hg)
      (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) (sq_nonneg _)))
  have hd : 0 < T-a := sub_pos.mpr hat
  have he : U = (T-a)*c := (mul_div_cancel₀ _ hd.ne').symm
  change U^2 ≤ (T-a)*occupation X g a T w
  rw [he] at hu ⊢
  linarith [mul_le_mul_of_nonneg_left hu hd.le]

variable [IsProbabilityMeasure μ] {hsym : J.Symmetric p}
    {hp : ∀ x, 0 ≤ p x} {h1 : ∑ x, p x = 1} (h : Chain (stationary hsym hp h1) μ X)
include h

theorem peak_occupation (f : S → ℝ) (ha : a ≤ T) :
    (∫ w, peak (occupation X f a) a T w ^ 2 ∂μ) ≤ (T-a)^2 * ∑ x, p x*f x^2 := by
  have he := integral_mono (h.peak_occupation_lp f ha).integrable_sq
    ((h.occupation_integrable (fun x => f x^2) a T).const_mul (T-a))
    (h.occupation_cauchy f ha)
  rw [integral_const_mul,h.occupation_stationary _ ha] at he
  exact he.trans (le_of_eq (by ring))

variable [Nonempty S]

theorem forward_backward_peak (f : S → ℝ) (ha : a ≤ T) :
    ∀ᵐ w ∂μ, peak (occupation X (J.L f) a) a T w ≤
      peak (J.dynkin X f a) a T w + peak (J.dynkin (h.rev T) f 0) 0 (T-a) w := by
  apply (h.occupation_regular _ _ _).ae_peak_le ha
  intro t ht
  filter_upwards [h.forward_backward T a t ht.1 ht.2 f] with w hw
  have h1 := (h.dynkin_regular f a T).le_peak ht w
  have h2 := (h.reverse T).dynkin_regular f 0 (T-a)
  have h3 := h2.le_peak (Set.right_mem_Icc.mpr (sub_nonneg.mpr ha)) w
  have h4 := h2.le_peak (show T-t ∈ Set.Icc 0 (T-a) from
    ⟨sub_nonneg.mpr ht.2,sub_le_sub_left ht.1 T⟩) w
  rw [abs_le] at h1 h3 h4 ⊢
  constructor <;> linarith [hw.1]

theorem peak_generator (f : S → ℝ) (ha : a ≤ T) :
    (∫ w, peak (occupation X (J.L f) a) a T w ^ 2 ∂μ) ≤
      128*(T-a)*(-(∑ x, p x*f x*J.L f x)) := by
  obtain ⟨hi,hf⟩ := h.peak_dynkin f ha
  obtain ⟨hj,hb⟩ := (h.reverse T).peak_dynkin f (sub_nonneg.mpr ha)
  have he := integral_mono_ae (h.peak_occupation_lp (J.L f) ha).integrable_sq
    ((hi.add hj).const_mul 2) (by
      filter_upwards [h.forward_backward_peak f ha] with w hw
      have hx := (h.occupation_regular (J.L f) a T).nonneg ha w
      exact (pow_le_pow_left₀ hx hw 2).trans (by
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (peak (J.dynkin X f a) a T w -
          peak (J.dynkin (h.rev T) f 0) 0 (T-a) w)]))
  rw [integral_const_mul,integral_add' hi hj] at he
  linarith

end JumpSystem.Chain
end Kawasaki
