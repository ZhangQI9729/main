import Kawasaki.ACRate
import Kawasaki.CommonWick

/-! Time calculus on the closed window. No condition on the path outside it. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Energy
open JumpSystem Comparison
variable {T s t a b : ℝ} {f g u v F G : ℝ → ℝ}

structure Changes (T : ℝ) (F f : ℝ → ℝ) : Prop where
  int : Integrable f (timeLaw T)
  eq : ∀ t ∈ Icc 0 T, F t = F 0 + ∫ r, f r ∂timeLaw t

theorem time_le (ht : t ≤ T) : timeLaw t ≤ timeLaw T :=
  Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl

theorem time_integral_le (ht : t ≤ T) (hi : Integrable f (timeLaw T))
    (hn : ∀ᵐ t ∂timeLaw T, 0 ≤ f t) :
    (∫ r, f r ∂timeLaw t) ≤ ∫ r, f r ∂timeLaw T := integral_mono_measure (time_le ht) hn hi

theorem from_rate (ht : 0 ≤ T) (h : ACRate G g 0 T)
    (he : ∀ t ∈ Icc 0 T, F t = G t) (hf : f =ᵐ[timeLaw T] g) : Changes T F f := by
  have hi : f =ᵐ[timeLaw T] deriv G := by
    filter_upwards [hf,ae_restrict_of_ae h.rate,ae_restrict_mem measurableSet_Ioc]
      with s hs hd hm
    rw [hs,(hd (by rw [uIcc_of_le ht]; exact Ioc_subset_Icc_self hm)).deriv]
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp h.ac.intervalIntegrable_deriv).congr
    hi.symm,fun t hs => ?_⟩
  have hu : uIcc (0:ℝ) t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht,uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
  rw [he _ hs,he _ (left_mem_Icc.mpr ht),integral_congr_ae (hi.filter_mono (ae_mono (time_le hs.2)))]
  unfold timeLaw
  rw [← intervalIntegral.integral_of_le hs.1,(h.ac.mono hu).integral_deriv_eq_sub]
  ring

namespace Changes

theorem lift (h : Changes T F f) (ht : 0 ≤ T) :
    ∃ U, ACRate U f 0 T ∧ ∀ t ∈ Icc 0 T, F t = U t := by
  have hp := ACRate.primitive ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr h.int)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => F 0) 0 T :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  refine ⟨(fun t => F 0 + ∫ r in (0:ℝ)..t, f r),⟨hc.add hp.ac,?_⟩,?_⟩
  · filter_upwards [hp.rate] with t hd ht'
    exact (hd ht').const_add (F 0)
  · intro t hs; dsimp only; rw [intervalIntegral.integral_of_le hs.1]; exact h.eq t hs

theorem const (T a : ℝ) : Changes T (fun _ => a) (fun _ => 0) :=
  ⟨integrable_const _,fun _ _ => by simp⟩

theorem primitive (hi : Integrable f (timeLaw T)) :
    Changes T (fun t => ∫ r, f r ∂timeLaw t) f :=
  ⟨hi,fun t _ => by simp [timeLaw]⟩

theorem add (h : Changes T F f) (k : Changes T G g) :
    Changes T (fun t => F t + G t) (fun t => f t + g t) := by
  refine ⟨h.int.add k.int,fun t ht => ?_⟩
  rw [h.eq t ht,k.eq t ht,integral_add (h.int.mono_measure (time_le ht.2))
    (k.int.mono_measure (time_le ht.2))]
  ring

theorem scale (h : Changes T F f) (a : ℝ) :
    Changes T (fun t => a * F t) (fun t => a * f t) := by
  refine ⟨h.int.const_mul a,fun t ht => ?_⟩
  rw [h.eq t ht,integral_const_mul,mul_add]

theorem mul (h : Changes T F f) (k : Changes T G g) (ht : 0 ≤ T) :
    Changes T (fun t => F t * G t) (fun t => f t * G t + F t * g t) := by
  obtain ⟨U,hu,eu⟩ := h.lift ht
  obtain ⟨V,hv,ev⟩ := k.lift ht
  have hr : ACRate (U*V) (fun t => f t*V t+U t*g t) 0 T :=
    ⟨hu.ac.mul hv.ac,by filter_upwards [hu.rate,hv.rate] with t hf hg hs using (hf hs).mul (hg hs)⟩
  apply from_rate ht hr (fun t hs => by rw [eu _ hs,ev _ hs]; rfl)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hs
  rw [eu _ (Ioc_subset_Icc_self hs),ev _ (Ioc_subset_Icc_self hs)]

theorem exponential (h : Changes T F f) (ht : 0 ≤ T) :
    Changes T (fun t => exp (F t)) (fun t => exp (F t)*f t) := by
  obtain ⟨U,hu,eu⟩ := h.lift ht
  have hr : ACRate (exp ∘ U) (fun t => exp (U t)*f t) 0 T :=
    ⟨ac_comp hu.ac Real.contDiff_exp,by filter_upwards [hu.rate] with t hf hs using (hf hs).exp⟩
  apply from_rate ht hr (fun t hs => by rw [eu _ hs]; rfl)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hs
  rw [eu _ (Ioc_subset_Icc_self hs)]

end Changes
end Kawasaki.Energy

