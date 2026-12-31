import Kawasaki.StateVersion

/-! Time L⁸ convergence to an abstract equivalence class implies Cauchy convergence on spacetime. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
open Comparison
variable {W E : Type} [MeasurableSpace W] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {P : Measure W} [IsProbabilityMeasure P] {τ : Measure ℝ} [IsFiniteMeasure τ]
    {f : ℕ → W × ℝ → E} {Z : W → Lp E 8 τ}

local instance : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩

omit [CompleteSpace E] in
theorem cauchy_slices (hm : ∀ n, Measurable (f n))
    (hi : ∀ n w, MemLp (fun t => f n (w,t)) 8 τ)
    (hz : TendstoInMeasure P (fun n => asTimeLp τ 8 (f n)) atTop Z) :
    CauchyInProbability (P.prod τ) f := by
  intro ε hε δ hδ
  by_contra! h
  choose i hi' j hj hh using h
  have h₁ : Tendsto i atTop atTop := tendsto_atTop_mono hi' tendsto_id
  have h₂ : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  obtain ⟨u,hu,hiu⟩ := (hz.comp h₁).exists_seq_tendsto_ae
  obtain ⟨v,hv,hjv⟩ := (hz.comp (h₂.comp hu.tendsto_atTop)).exists_seq_tendsto_ae
  let k := u ∘ v
  have hs : TendstoInMeasure (P.prod τ) (fun n => f (i (k n)) - f (j (k n))) atTop 0 := by
    apply slices_measure (fun n => (hm _).sub (hm _)) measurable_const
    filter_upwards [hiu,hjv] with w hw hw'
    have he := (hw.comp hv.tendsto_atTop).sub hw'
    rw [sub_self] at he
    refine TendstoInMeasure.congr (fun n => ?_) (Lp.coeFn_zero _ _ _)
      (tendstoInMeasure_of_tendsto_Lp he)
    simp only [Function.comp_apply,asTimeLp_eq (hi _ _)]
    exact (Lp.coeFn_sub _ _).trans
      (((hi (i (k n)) w).coeFn_toLp).sub ((hi (j (k n)) w).coeFn_toLp))
  obtain ⟨n,hn⟩ := (tendstoInMeasure_iff_dist.mp hs ε hε |>.eventually
    (gt_mem_nhds hδ)).exists
  simp only [Pi.sub_apply,Pi.zero_apply,dist_zero_right,← dist_eq_norm] at hn
  exact (hh (k n)).not_ge hn.le

end Kawasaki

