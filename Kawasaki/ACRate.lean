import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Chain rule for a signed absolutely continuous compensator,
without any continuity assumption on its rate. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {a b s t : ℝ} {A q φ dφ : ℝ → ℝ}

theorem ac_comp (ha : AbsolutelyContinuousOnInterval A a b)
    (hf : ContDiff ℝ 1 φ) : AbsolutelyContinuousOnInterval (φ ∘ A) a b := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn ha.continuousOn) hf.locallyLipschitz.locallyLipschitzOn
  rw [absolutelyContinuousOnInterval_iff] at *
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := ha (ε/(K+1)) (by positivity)
  refine ⟨δ,hδ,fun E he hd => ?_⟩
  have he' := hu E he hd
  calc
    _ ≤ ∑ i ∈ range E.1, (K:ℝ)*dist (A (E.2 i).1) (A (E.2 i).2) :=
      sum_le_sum fun i hi => hK.dist_le_mul _ (Set.mem_image_of_mem _ (he.1 i hi).1)
        _ (Set.mem_image_of_mem _ (he.1 i hi).2)
    _ ≤ K * (ε/(K+1)) := by rw [← mul_sum]; gcongr
    _ < (K+1) * (ε/(K+1)) := by gcongr; linarith
    _ = ε := mul_div_cancel₀ _ (by positivity)

structure ACRate (A q : ℝ → ℝ) (a b : ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval A a b
  rate : ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt A (q x) x

namespace ACRate

theorem primitive (hi : IntervalIntegrable q volume a b) :
    ACRate (fun t => ∫ r in a..t, q r) q a b :=
  ⟨hi.absolutelyContinuousOnInterval_intervalIntegral (by simp),
    hi.ae_hasDerivAt_integral.mono fun _ h hx => h hx a (by simp)⟩

theorem mono (h : ACRate A q a b) (hs : Set.uIcc s t ⊆ Set.uIcc a b) :
    ACRate A q s t :=
  ⟨h.ac.mono hs,h.rate.mono fun _ he hx => he (hs hx)⟩

theorem chain (h : ACRate A q a b) (hf : ∀ x, HasDerivAt φ (dφ x) x)
    (hd : Continuous dφ) (c : ℝ) :
    IntervalIntegrable (fun x => dφ (c-A x)*q x) volume a b ∧
    (∫ x in a..b, dφ (c-A x)*q x) = φ (c-A a) - φ (c-A b) := by
  let ψ (x : ℝ) := -φ (c-x)
  have hp (x : ℝ) : HasDerivAt ψ (dφ (c-x)) x := by
    have he := ((hf _).comp x ((hasDerivAt_id' x).const_sub c)).neg
    simpa using he
  have hc : ContDiff ℝ 1 ψ := by
    have he : deriv ψ = fun x => dφ (c-x) := funext fun x => (hp x).deriv
    rw [contDiff_one_iff_deriv,he]
    exact ⟨fun x => (hp x).differentiableAt,hd.comp (continuous_const.sub continuous_id)⟩
  have hg := ac_comp h.ac hc
  have he : ∀ᵐ x, x ∈ Set.uIoc a b → deriv (ψ ∘ A) x = dφ (c-A x)*q x :=
    h.rate.mono fun x hx ht => ((hp (A x)).comp x (hx (Set.uIoc_subset_uIcc ht))).deriv
  refine ⟨hg.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr he),?_⟩
  rw [← intervalIntegral.integral_congr_ae he,hg.integral_deriv_eq_sub]
  simp only [Function.comp_apply,ψ]
  ring

end ACRate
end Kawasaki.JumpSystem

