import Kawasaki.LocalExit
import Kawasaki.PeakLoss

/-! At equal endpoint states the continuous part controls the
exponential loss. At different states the initial value alone bounds
the loss and is measurable before the transition. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    {p : S → ℝ} {hsym : J.Symmetric p} {hp : ∀ x, 0 ≤ p x} {h1 : ∑ x, p x = 1}
    {a s t : ℝ}
variable [IsProbabilityMeasure μ] [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq S]
    {U : ℝ → Ω → ℝ} {C L R A T : ℝ} (g : Chain (stationary hsym hp h1) μ X)

theorem Chain.loss (hm : ∀ s, Measurable[g.past s] (U s))
    (hi : ∀ s, Integrable (U s) μ) (hp : ∀ s w, 0 ≤ U s w)
    (hc : 0 ≤ C) (hb : ∀ s w, U s w ≤ C)
    (hr : ∀ s, ∀ᵐ w ∂μ, ∑ b, J.rate (X s w) b ≤ R) (hr' : 0 ≤ R)
    (hl : ∀ s t, s ≤ t → ∀ᵐ w ∂μ, X s w = X t w →
      U s w - U t w ≤ L*(t-s)*U s w) (hl' : 0 ≤ L)
    (he : ∀ s, (∫ w, U s w ∂μ) ≤ A) (s t : ℝ) (hst : s ≤ t) :
    (∫ w, max (U s w-U t w) 0 ∂μ) ≤ (R+L)*A*(t-s) := by
  have hh := g.missed_int (hm s) (hp s) hc (hb s) t
  have hu := g.missed_le hst (hm s) (hi s) (hp s) hc (hb s) (hr s)
  have hp' : 0 ≤ L*(t-s) := mul_nonneg hl' (sub_nonneg.mpr hst)
  let D := fun w => missed X (U s) s w (X t w)
  apply le_trans (b := ∫ w, D w + L*(t-s)*U s w ∂μ)
  · apply integral_mono_ae (((hi s).sub (hi t)).sup (integrable_const 0))
      (hh.add ((hi s).const_mul _))
    filter_upwards [hl s t hst] with w hw
    change max (U s w-U t w) 0 ≤ missed X (U s) s w (X t w) + L*(t-s)*U s w
    have hm' := mul_nonneg hp' (hp s w)
    unfold missed
    split
    next hx => rw [zero_add]; exact max_le (hw hx) hm'
    exact max_le (by linarith [hp t w]) (add_nonneg (hp s w) hm')
  rw [integral_add hh ((hi s).const_mul _),integral_const_mul]
  apply (add_le_add hu le_rfl).trans
  rw [← add_mul,← add_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he s)
    (add_nonneg hr' hl')) (sub_nonneg.mpr hst)

theorem Chain.exponential_peak (hm : ∀ s, Measurable[g.past s] (U s))
    (hb : ∀ s w, U s w ≤ C) (hreg : RegularOn U a T)
    (hr : ∀ s, ∀ᵐ w ∂μ, ∑ b, J.rate (X s w) b ≤ R) (hr' : 0 ≤ R)
    (hl : ∀ s t, s ≤ t → ∀ᵐ w ∂μ, X s w = X t w → U s w - U t w ≤ L*(t-s))
    (hl' : 0 ≤ L) (he : ∀ s, (∫ w, exp (U s w) ∂μ) ≤ A) (hA : 0 ≤ A)
    (ha : a ≤ T) :
    Integrable (peak (fun s w => exp (U s w)) a T) μ ∧
    (∫ w, peak (fun s w => exp (U s w)) a T w ∂μ) ≤ A+(R+L)*A*(T-a) := by
  let V (s : ℝ) (w : Ω) := exp (U s w)
  have hv (s : ℝ) : Measurable[g.past s] (V s) := (hm s).exp
  have hx (s : ℝ) : Measurable (V s) := (hv s).mono (g.past.le s) le_rfl
  have hp (s : ℝ) (w : Ω) : 0 ≤ V s w := (exp_pos _).le
  have hu (s : ℝ) (w : Ω) : |V s w| ≤ exp C := by
    rw [abs_of_nonneg (hp s w)]; exact exp_le_exp.mpr (hb s w)
  have hi (s : ℝ) : Integrable (V s) μ := Integrable.of_bound (hx s).aestronglyMeasurable
    (exp C) (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hu s w)
  have hs : RegularOn V a T :=
    ⟨fun w r h => Real.continuous_exp.continuousAt.comp_continuousWithinAt
      (hreg.right w r h),fun w => ⟨exp C,fun r _ => hu r w⟩⟩
  have hL (s t : ℝ) (hst : s ≤ t) : ∀ᵐ w ∂μ, X s w = X t w →
      V s w - V t w ≤ L*(t-s)*V s w := by
    filter_upwards [hl s t hst] with w hw hst'
    have ha := mul_le_mul_of_nonneg_right (add_one_le_exp (U t w-U s w)) (hp s w)
    change _ ≤ exp _ * exp _ at ha
    rw [← exp_add,sub_add_cancel] at ha
    exact le_trans (b := (U s w-U t w)*V s w) (by unfold V at *; linarith)
      (mul_le_mul_of_nonneg_right (hw hst') (hp s w))
  obtain ⟨h₁,h₂⟩ := peak_loss hi hp hx (mul_nonneg (add_nonneg hr' hl') hA)
    (g.loss hv hi hp (exp_pos C).le (fun r w => exp_le_exp.mpr (hb r w)) hr hr' hL hl' he) ha hs
  exact ⟨h₁,h₂.trans (add_le_add (he T) le_rfl)⟩

end Kawasaki.JumpSystem
