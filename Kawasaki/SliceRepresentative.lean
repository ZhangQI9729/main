import Kawasaki.CauchySlices

/-! Identification of a spacetime representative of an arbitrary L⁸-valued probabilistic limit. -/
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

omit [CompleteSpace E] [SecondCountableTopology E] [IsFiniteMeasure τ]
    [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure P] in
theorem match_slices {g : W × ℝ → E} {u : ℕ → ℕ} (hu : StrictMono u)
    (hi : ∀ n w, MemLp (fun t => f n (w,t)) 8 τ)
    (hz : TendstoInMeasure P (fun n => asTimeLp τ 8 (f n)) atTop Z)
    (he : ∀ᵐ w ∂P, ∀ᵐ t ∂τ, Tendsto (fun n => f (u n) (w,t)) atTop (𝓝 (g (w,t)))) :
    ∀ᵐ w ∂P, (Z w : ℝ → E) =ᵐ[τ] (fun t => g (w,t)) := by
  obtain ⟨v,hv,hv'⟩ := (hz.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [he,hv'] with w hw hz'
  obtain ⟨r,hr,hr'⟩ := (tendstoInMeasure_of_tendsto_Lp hz').exists_seq_tendsto_ae
  filter_upwards [hw,hr',ae_all_iff.mpr (fun n => (hi n w).coeFn_toLp)] with t ht ht' hi'
  refine tendsto_nhds_unique ht' ?_
  apply ((ht.comp hv.tendsto_atTop).comp hr.tendsto_atTop).congr
  intro n
  simp only [Function.comp_apply,asTimeLp_eq (hi _ w)]
  exact (hi' _).symm

theorem slice_representative (hm : ∀ n, Measurable (f n))
    (hi : ∀ n w, MemLp (fun t => f n (w,t)) 8 τ)
    (hz : TendstoInMeasure P (fun n => asTimeLp τ 8 (f n)) atTop Z) :
    ∃ g : W × ℝ → E, Measurable g ∧ ∀ᵐ w ∂P, (Z w : ℝ → E) =ᵐ[τ] (fun t => g (w,t)) := by
  obtain ⟨g,hg,u,hu,he⟩ := borel_versions (fun _ : Unit => P.prod τ) f hm
    (fun _ => cauchy_slices hm hi hz)
  exact ⟨g,hg,match_slices hu hi hz (Measure.ae_ae_of_ae_prod (he ()).1)⟩

end Kawasaki

