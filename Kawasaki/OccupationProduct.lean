import Kawasaki.Dynkin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Product rule for the continuous finite-variation part, followed by
the pathwise expansion of the product of two Dynkin martingales. -/
open MeasureTheory Filter
noncomputable section
namespace Kawasaki.JumpSystem

theorem primitive_product {s t : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume s t) (hg : IntervalIntegrable g volume s t) :
    (∫ r in s..t, f r*(∫ v in s..r, g v)) + (∫ r in s..t, g r*(∫ v in s..r, f v)) =
      (∫ v in s..t, f v)*(∫ v in s..t, g v) := by
  have hp : s ∈ Set.uIcc s t := by simp
  have hu := hf.absolutelyContinuousOnInterval_intervalIntegral hp
  have hv := hg.absolutelyContinuousOnInterval_intervalIntegral hp
  rw [← intervalIntegral.integral_add (hf.mul_continuousOn hv.continuousOn)
    (hg.mul_continuousOn hu.continuousOn)]
  have he := hu.integral_deriv_mul_eq_sub hv
  rw [intervalIntegral.integral_same,zero_mul,sub_zero] at he
  rw [← he]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hf.ae_hasDerivAt_integral,hg.ae_hasDerivAt_integral] with x hx hy h
  have hi : x ∈ Set.uIcc s t := Set.uIoc_subset_uIcc h
  rw [(hx hi s hp).deriv,(hy hi s hp).deriv,mul_comm (g x)]

variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}

def futureCross (J : JumpSystem S B) (X : ℝ → Ω → S) (f g : S → ℝ) (s t : ℝ) (w : Ω) :=
  ∫ r in s..t, J.L f (X r w) * J.dynkin X g r t w

namespace Chain
variable (h : Chain ℓ μ X) (f g : S → ℝ) {s t : ℝ}
include h

theorem occupation_sub (f g : S → ℝ) (s t : ℝ) (w : Ω) :
    occupation X (f-g) s t w = occupation X f s t w - occupation X g s t w :=
  intervalIntegral.integral_sub (h.time_integrable f s t w) (h.time_integrable g s t w)

theorem futureCross_eq (hst : s ≤ t) (w : Ω) :
    J.futureCross X f g s t w =
      occupation X (J.L f) s t w*(g (X t w)-occupation X (J.L g) s t w) -
      occupation X (J.L f*g) s t w +
      (∫ r in s..t, J.L f (X r w)*occupation X (J.L g) s r w) := by
  let c := g (X t w)-occupation X (J.L g) s t w
  have he : J.futureCross X f g s t w =
      ∫ r in s..t, J.L f (X r w)*c - (J.L f*g) (X r w) +
        J.L f (X r w)*occupation X (J.L g) s r w := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hst] at hr
    dsimp only [c,Pi.mul_apply]
    rw [dynkin_of_le hr.2,← h.occupation_add _ s r t]
    ring
  have hi := h.time_integrable (J.L f) s t w
  have hc := hi.mul_continuousOn (h.continuous_occupation (J.L g) s w).continuousOn
  have ha := hi.mul_continuousOn (continuousOn_const (c := c))
  have hb := h.time_integrable (J.L f*g) s t w
  rw [he,intervalIntegral.integral_add (ha.sub hb) hc,intervalIntegral.integral_sub ha hb,
    intervalIntegral.integral_mul_const]
  rfl

theorem dynkin_product (hst : s ≤ t) (w : Ω) :
    J.dynkin X f s t w * J.dynkin X g s t w - occupation X (J.bracket f g) s t w =
      J.dynkin X (f*g) s t w - f (X s w)*J.dynkin X g s t w -
        g (X s w)*J.dynkin X f s t w - J.futureCross X f g s t w - J.futureCross X g f s t w := by
  have hp : (∫ r in s..t, J.L f (X r w)*occupation X (J.L g) s r w) +
      (∫ r in s..t, J.L g (X r w)*occupation X (J.L f) s r w) =
      occupation X (J.L f) s t w * occupation X (J.L g) s t w :=
    primitive_product (h.time_integrable (J.L f) s t w) (h.time_integrable (J.L g) s t w)
  rw [h.futureCross_eq f g hst,h.futureCross_eq g f hst,bracket_eq,h.occupation_sub,
    h.occupation_sub,mul_comm (J.L f) g,mul_comm (J.L g) f]
  simp only [dynkin_of_le hst,Pi.mul_apply]
  linear_combination hp

end Chain
end Kawasaki.JumpSystem
