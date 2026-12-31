import Kawasaki.FrozenMarkov

/-! Change probability weighted by an arbitrary bounded past
observation. A bound on the exit rate at the initial state suffices. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    {p : S → ℝ} {hsym : J.Symmetric p} {hp : ∀ x, 0 ≤ p x} {h1 : ∑ x, p x = 1}
    {a s t : ℝ}

theorem local_exit (J : JumpSystem S B) {f : S → ℝ} {x : S} {A : ℝ}
    (ht : 0 ≤ t) (hp : ∀ z, 0 ≤ f z) (hb : ∀ z, f z ≤ A) (hz : f x = 0) :
    J.P t f x ≤ (∑ b, J.rate x b)*t*A := by
  have he := J.P_integral 0 t f x
  rw [J.P_zero_apply,hz,sub_zero] at he
  have hu : J.P t f x ≤ (∑ b, J.rate x b)*A*(t-0) := by
    rw [← he]
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr ht)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [Set.uIoc_of_le ht] at hr
    rw [(J.P_deriv f x r).unique (J.P_deriv' f x r),J.L_apply,Real.norm_eq_abs,Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro b _
    rw [abs_mul,abs_of_nonneg (J.nonneg _ _)]
    have hu (z : S) : J.P r f z ≤ A := by
      simpa only [P_const] using J.P_mono hr.1.le (g := fun _ => A) hb z
    have hv := J.P_nonneg hr.1.le hp
    apply mul_le_mul_of_nonneg_left _ (J.nonneg _ _)
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hv _)).trans (hu _),
      (sub_le_self _ (hv _)).trans (hu _)⟩
  exact hu.trans_eq (by ring)

variable [IsProbabilityMeasure μ] [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq S]
    (g : Chain (stationary hsym hp h1) μ X)
    {U : Ω → ℝ} {C R : ℝ}

def missed (X : ℝ → Ω → S) (U : Ω → ℝ) (s : ℝ) (w : Ω) (x : S) :=
  if X s w = x then 0 else U w

omit [IsProbabilityMeasure μ] in
theorem Chain.missed_meas (hm : Measurable[g.past s] U) :
    Measurable[g.past s] (missed X U s) := by
  have he : Measurable[g.past s] (X s) := g.adapted_state (le_refl s)
  letI : MeasurableSpace Ω := g.past s
  exact measurable_pi_lambda _ fun x => Measurable.ite
    (measurableSet_eq_fun he measurable_const)
      measurable_const hm

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem missed_bound (X : ℝ → Ω → S) (s : ℝ) (hp : ∀ w, 0 ≤ U w)
    (hc : 0 ≤ C) (hb : ∀ w, U w ≤ C) (w : Ω) : ‖missed X U s w‖ ≤ C := by
  apply (pi_norm_le_iff_of_nonneg hc).mpr
  intro x
  rw [Real.norm_eq_abs,missed]
  split
  · rwa [abs_zero]
  rw [abs_of_nonneg (hp _)]; exact hb _

theorem Chain.missed_int (hm : Measurable[g.past s] U)
    (hp : ∀ w, 0 ≤ U w) (hc : 0 ≤ C) (hb : ∀ w, U w ≤ C) (t : ℝ) :
    Integrable (fun w => missed X U s w (X t w)) μ := by
  have hh : Measurable (fun q : S × (S → ℝ) => q.2 q.1) :=
    measurable_from_prod_countable_right fun i => measurable_pi_apply i
  exact Integrable.of_bound (hh.comp ((g.measurable t).prodMk
    ((g.missed_meas hm).mono (g.past.le _) le_rfl))).aestronglyMeasurable C
      (ae_of_all _ fun w => (norm_le_pi_norm _ _).trans (missed_bound X s hp hc hb w))

theorem Chain.missed_le (hst : s ≤ t) (hm : Measurable[g.past s] U)
    (hi : Integrable U μ) (hp : ∀ w, 0 ≤ U w) (hc : 0 ≤ C) (hb : ∀ w, U w ≤ C)
    (hr : ∀ᵐ w ∂μ, ∑ b, J.rate (X s w) b ≤ R) :
    (∫ w, missed X U s w (X t w) ∂μ) ≤ R*(t-s)*∫ w, U w ∂μ := by
  rw [g.frozen hst (g.missed_meas hm) (missed_bound X s hp hc hb),← integral_const_mul]
  apply integral_mono_of_nonneg _ (hi.const_mul _)
  · filter_upwards [hr] with w hw
    have h₁ (x : S) : 0 ≤ missed X U s w x := by
      unfold missed; split
      · exact le_rfl
      exact hp _
    have h₂ (x : S) : missed X U s w x ≤ U w := by
      unfold missed; split
      · exact hp _
      exact le_rfl
    exact (J.local_exit (sub_nonneg.mpr hst) h₁ h₂ (by simp [missed])).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hst)) (hp w))
  exact ae_of_all _ fun w => J.P_nonneg (sub_nonneg.mpr hst) (by
    intro x; unfold missed; split
    · exact le_rfl
    exact hp _) _

end Kawasaki.JumpSystem
