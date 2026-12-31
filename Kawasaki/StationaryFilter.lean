import Kawasaki.PastResponse

/-! Scalar response to a stationary finite-state input, as a
measurable function of the past, with deterministic bounds. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    {p : S → ℝ} {hsym : J.Symmetric p} {hp : ∀ x, 0 ≤ p x} {h1 : ∑ x, p x = 1}
    {a s t : ℝ}

def response (X : ℝ → Ω → S) (a : ℝ) (f : S → ℝ) (t : ℝ) (w : Ω) :=
  pastExp a (fun r => f (X r w)) t

theorem response_abs (ha : 0 < a) (X : ℝ → Ω → S) (f : S → ℝ) (t : ℝ) (w : Ω) :
    |response X a f t w| ≤ ‖f‖/a :=
  pastExp_abs ha (fun r => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm f _) t

namespace Chain
variable (h : Chain ℓ μ X)

include h in
theorem response_diff (ha : 0 < a) (f : S → ℝ) (hst : s ≤ t) (w : Ω) :
    |response X a f t w - response X a f s w| ≤ 2*‖f‖*(t-s) :=
  pastExp_diff ha (h.time_measurable w f)
    (fun r => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm f _) hst

include h in
theorem response_right (ha : 0 < a) (f : S → ℝ) (s : ℝ) (w : Ω) :
    HasDerivWithinAt (fun t => response X a f t w)
      (f (X s w)-a*response X a f s w) (Ici s) s := by
  refine pastExp_right ha (h.time_measurable w f)
    (C := ‖f‖) (fun r => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm f _) ?_
  obtain ⟨b,hb,he⟩ := (h.regular w).1 s
  exact ⟨b,hb,fun r h₁ h₂ => congrArg f (he r h₁ h₂)⟩

theorem response_adapted (a : ℝ) (f : S → ℝ) (s : ℝ) :
    Measurable[h.past s] (response X a f s) := by
  have hm : Measurable[(h.past s).prod inferInstance] (fun z : Ω × ℝ =>
      exp (a*(z.2-s))*f (X (min z.2 s) z.1)) :=
    (measurable_const.mul (measurable_snd.sub_const s)).exp.mul (h.progressive s f)
  have he := @StronglyMeasurable.integral_prod_right' Ω ℝ ℝ (h.past s) _
    (volume.restrict (Iic s)) _ _ _ _ hm.stronglyMeasurable
  convert he.measurable using 1
  funext w
  apply setIntegral_congr_fun measurableSet_Iic
  intro r hr
  simp only [min_eq_left (mem_Iic.mp hr)]

variable [MeasurableSpace S] [MeasurableSingletonClass S]

def readPast (a : ℝ) (f : S → ℝ) (w : StepSample S) :=
  pastExp a (fun r => f (w.val r)) 0

theorem readPast_meas (a : ℝ) (f : S → ℝ) : Measurable (readPast a f) := by
  have hm : Measurable (fun z : StepSample S × ℝ =>
      exp (a*(z.2-0))*f (z.1.val z.2)) :=
    (measurable_const.mul (measurable_snd.sub_const 0)).exp.mul (StepSample.joint f)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Iic 0))).measurable

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem response_read (a : ℝ) (f : S → ℝ) (s : ℝ) (w : Ω) :
    response X a f s w = readPast a f (h.shifted s w) := pastExp_shift _ _ _

end Chain
end Kawasaki.JumpSystem
