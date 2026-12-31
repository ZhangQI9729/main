import Kawasaki.EnergyLinearGradient

/-! A regular nonlinear reference and any linear convolution with the same noise differ by a finite-energy trajectory. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}
variable {ht : 0 ≤ T} {w : Noise T} {X Y Z : Trajectory T} {p : Phase}

theorem SameIncrements.finite (h : SameIncrements ν A χ T x y f) (ht : 0 ≤ T)
    (hx : Ready M D χ T φ x f) (hy : Ready M D 0 T φ y 0) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hX : ∀ s, unfoldPath ht X s = loc (x s)) (hY : ∀ s, unfoldPath ht Y s = loc (y s)) :
    FiniteEnergy ht ρ χ (X-Y) := by
  obtain ⟨B,hB⟩ := h.gradient_bound ht hx hy hn
  obtain ⟨C,hC⟩ := dual_exists H
  let U r := roughCost C (x r - y r)
  have hu : Integrable U (timeLaw T) := time_int ((roughCost_cont C).comp (hx.cont.sub hy.cont)) T
  let R := (ν+χ)*B + χ/2*(∫ r, U r ∂timeLaw T)
  suffices Spends ht ρ ν χ (X-Y) R from this.finite H hn hc
  intro J hJ
  have hg : Integrable (fun r => gradient J (x r-y r)) (timeLaw T) :=
    time_int ((gradient_cont H J).comp (hx.cont.sub hy.cont)) T
  have he : outlay ht ρ ν χ J (X-Y) ≤ ∫ r,
      ((ν+χ)*gradient J (x r-y r) + χ/2*U r) ∂timeLaw T := by
    apply integral_mono_ae (time_int ((fee_cont ρ ν χ J).comp (unfold_cont ht (X-Y))) T)
      ((hg.const_mul (ν+χ)).add (hu.const_mul (χ/2)))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr' := Ioc_subset_Icc_self hr
    have hz : RealAt 0 (x r-y r) := by
      rw [RealAt,data_sub]
      refine ⟨?_,real_sub (hx.mass r hr').2 (hy.mass r hr').2⟩
      simp only [Pi.sub_apply,data,(hx.mass r hr').1,(hy.mass r hr').1,sub_self,Complex.ofReal_zero]
    simp only [Function.comp_apply,Pi.add_apply,unfold_sub,hX,hY,← loc_sub,fee_loc,payment,U]
    linarith [mul_le_mul_of_nonneg_left (hC.quartic_le hJ hz) hc]
  rw [integral_add (hg.const_mul _) (hu.const_mul _),integral_const_mul,integral_const_mul] at he
  exact he.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hB J) (by positivity)) _)

end Kawasaki.Energy

