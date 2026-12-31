import Kawasaki.ShiftEquation

/-! A scalar linear integral equation for an L¹ representative.
The initial value and terminal value are imposed separately from the
almost-everywhere identity. No regularity of the given density is used. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {J Ω : Type} [DecidableEq J] {u : J → ℝ} {i : J} {s t a b v : ℝ}
    {F G : (J → ℝ) → ℝ}

theorem slice_ode {R B p c : ℝ → ℝ} (hi : Integrable B unitTime)
    (he : ∀ᵐ t ∂unitTime, R t = a + ∫ r in (0:ℝ)..t, B r)
    (he' : R 1 = a + ∫ r in (0:ℝ)..1, B r)
    (hc : Continuous c) (hp : ∀ t, HasDerivAt p (c t) t)
    (hb : ∀ᵐ t ∂unitTime, B t = c t * R t) :
    R 1 * exp (-p 1) = a * exp (-p 0) := by
  let Y (t) := a + ∫ r in (0:ℝ)..t, B r
  have hint : IntervalIntegrable B volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  have hY : ContinuousOn Y (Icc 0 1) := by
    apply continuousOn_const.add
    rw [← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    exact intervalIntegral.continuousOn_primitive_interval' hint
      (by simp)
  let g (s) := c s * Y s
  have hg : ContinuousOn g (Icc 0 1) := hc.continuousOn.mul hY
  have ha : B =ᵐ[unitTime] g := by
    filter_upwards [he,hb] with t ht ht'
    rw [ht',ht]
  have hy (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : Y s = a + ∫ r in (0:ℝ)..s, g r := by
    simp only [Y,intervalIntegral.integral_of_le hs.1]
    exact congrArg (fun x => a+x) (integral_congr_ae (ha.filter_mono
      (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl))))
  have hd (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivAt Y (g s) s := by
    have ht := Ioo_subset_Icc_self hs
    have hm : Icc (0:ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hj : IntervalIntegrable g volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (hg.integrableOn_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
    have hu := intervalIntegral.integral_hasDerivAt_right hj
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) s hs)
      (hg.continuousAt hm)
    exact (hu.const_add a).congr_of_eventuallyEq (Eventually.mono hm hy)
  have hp' : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_slope (fun t => Y t * exp (-p t)) (fun _ => 0)
    zero_lt_one (hY.mul (Real.continuous_exp.comp hp'.neg).continuousOn) (by
      intro t ht
      convert (hd t ht).mul (hp t).neg.exp using 1
      simp only [g]; ring)
  have h₀ : Y 0 = a := by simp [Y]
  have h₁ : R 1 = Y 1 := he'
  rw [h₁]
  simpa [h₀,sub_eq_zero] using hs.symm

end Kawasaki.Reversal
