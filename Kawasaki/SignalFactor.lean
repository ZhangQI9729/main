import Kawasaki.SignalNoise

/-! Weighted transforms for the sum of any finite family of future
gradient increments and one orthogonal direction. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}
variable {a d ν A χ m₀ : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}
variable {D : Type} [mD : MeasurableSpace D] {Q : Measure D} [IsProbabilityMeasure Q]
    {π : D → W} {ξ : Isonormal Q SpaceTime} {s t T : ℝ}
open Submodule
namespace SignalNoise
variable {Z : Isonormal (P.prod Q) SpaceTime} {u : ℝ≥0} {A₀ : Set W}
    (h : SignalNoise P Q N a d Z)
include h

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem later (i : Probe × ℝ≥0) :
    ∀ᵐ z ∂P.prod Q, Z.action (laterFamily a d u i) z =
      inc (N i.1) u.val (max u i.2).val z.1 := by
  let x := signalFamily a d (i.1,max u i.2)
  let y := signalFamily a d (i.1,u)
  rw [laterFamily,map_sub]
  filter_upwards [Lp.coeFn_sub (Z.action x) (Z.action y),h.signal (i.1,max u i.2),
    h.signal (i.1,u)] with z he h1 h2
  rw [he,Pi.sub_apply]
  exact congrArg₂ (· - ·) h1 h2

variable (hN : ProbeMartingales P 𝓕 a d N) (hA : MeasurableSet[𝓕 u.val] A₀)
include hN hA

theorem finite {x : SpaceTime} (hx : x ∈ (Isonormal.generated (signalFamily a d))ᗮ)
    (S : Finset (Probe × ℝ≥0)) (c : Probe × ℝ≥0 → ℝ) :
    WaveFactor (P.prod Q) (Prod.fst ⁻¹' A₀)
      (Z.action ((∑ i ∈ S, c i • laterFamily a d u i) + x)) := by
  have hh : DeterministicBrackets P 𝓕 (fun i : Probe × ℝ≥0 => N i.1)
      (fun i j => i.1.energy j.1 a d) := fun T hT i j => hN.bracket T hT i.1 j.1
  have hf := hh.future hA S c (fun i => max u i.2) (fun _ => le_max_left _ _)
  obtain ⟨G,hG⟩ := h.perp x hx
  simp only [map_add,map_sum,map_smul]
  apply (hf.independent_add (𝓕.le _ _ hA) G).congr
  have he := lp_sum_rep (fun i => Z.action (laterFamily a d u i))
    (fun i z => inc (N i.1) u.val (max u i.2).val z.1) (h.later (u := u)) S c
  filter_upwards [he,hG,Lp.coeFn_add (∑ i ∈ S, c i • Z.action (laterFamily a d u i))
    (Z.action x)] with z hz hz' hg
  exact (congrArg₂ (· + ·) hz.symm hz'.symm).trans hg.symm

theorem factor {x : SpaceTime} (hx : AfterTime u.val x) :
    WaveFactor (P.prod Q) (Prod.fst ⁻¹' A₀) (Z.action x) := by
  obtain ⟨y,hy,hz⟩ := hx.split a d
  let R := {F : Lp ℝ 2 (P.prod Q) | WaveFactor (P.prod Q) (Prod.fst ⁻¹' A₀) F}
  let f (v : SpaceTime) := Z.action (v + (x-y))
  have hc : Continuous f := Z.action.continuous.comp (continuous_id.add continuous_const)
  have he : (↑(span ℝ (range (laterFamily a d u))) : Set SpaceTime) ⊆ f ⁻¹' R := by
    intro v hv
    obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
    exact h.finite hN hA hz c.support c
  have hf : f y ∈ R := closure_minimal he ((WaveFactor.closed _ _).preimage hc) hy
  rw [show f y = Z.action x by unfold f; rw [add_sub_cancel]] at hf
  exact hf

end SignalNoise
end Kawasaki
