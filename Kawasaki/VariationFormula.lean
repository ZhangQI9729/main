import Kawasaki.PositiveGain

/-! Variation of constants for an integral equation with only an
integrable right hand side. The initial difference is zero. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}

variable {L X F : ℝ → ℝ}

theorem relax_primitive (b t r : ℝ) :
    (∫ s in (0:ℝ)..r, b * relax b t s) = relax b t r - relax b t 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    ((continuous_const.mul (relax_cont _ _)).intervalIntegrable _ _)
  intro s _
  convert (((hasDerivAt_id' s).const_sub t).const_mul (-b)).exp using 1
  simp only [relax,Pi.mul_apply]; ring

theorem variation (ht : 0 ≤ t) (hi : Integrable L (timeLaw t))
    (hx : ∀ r ∈ Icc 0 t, X r = ∫ s in (0:ℝ)..r, L s)
    (hl : ∀ r, L r = -b * X r - a * F r) :
    X t = -a * ∫ r in Ioc 0 t, relax b t r * F r := by
  have hp := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hi
  have hg : IntervalIntegrable (fun r => b * relax b t r) volume 0 t :=
    (continuous_const.mul (relax_cont b t)).intervalIntegrable _ _
  have hh := JumpSystem.primitive_product hp hg
  rw [← intervalIntegral.integral_add
    (hp.mul_continuousOn (hg.absolutelyContinuousOnInterval_intervalIntegral
      (by simp : (0:ℝ) ∈ uIcc 0 t)).continuousOn)
    (hg.mul_continuousOn (hp.absolutelyContinuousOnInterval_intervalIntegral
      (by simp : (0:ℝ) ∈ uIcc 0 t)).continuousOn)] at hh
  have he : (∫ r in (0:ℝ)..t, L r * (∫ s in (0:ℝ)..r, b * relax b t s) +
      b * relax b t r * ∫ s in (0:ℝ)..r, L s) + (∫ r in (0:ℝ)..t, relax b t 0 * L r) =
      ∫ r in (0:ℝ)..t, -a * (relax b t r * F r) := by
    have hj := (hp.mul_continuousOn (hg.absolutelyContinuousOnInterval_intervalIntegral
      (by simp : (0:ℝ) ∈ uIcc 0 t)).continuousOn).add
        (hg.mul_continuousOn (hp.absolutelyContinuousOnInterval_intervalIntegral
          (by simp : (0:ℝ) ∈ uIcc 0 t)).continuousOn)
    rw [← intervalIntegral.integral_add (f := fun r =>
      L r * (∫ s in (0:ℝ)..r, b * relax b t s) + b * relax b t r * ∫ s in (0:ℝ)..r, L s)
      hj (hp.const_mul _)]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht] at hr
    dsimp only
    rw [relax_primitive,← hx r hr,hl]
    ring
  rw [hh,relax_primitive,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,← hx t (right_mem_Icc.mpr ht),
    show relax b t t = 1 by simp [relax],intervalIntegral.integral_of_le ht] at he
  linarith

end Kawasaki.Comparison

