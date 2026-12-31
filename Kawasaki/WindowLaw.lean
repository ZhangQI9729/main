import Kawasaki.WindowRead
import Kawasaki.PathLaw

/-! p:unique(i)–(ii) for two solutions existing only up to T. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Comparison
open RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ D T M a d : ℝ} {φ : ℕ → ℕ}
    {z : ℕ → Window T} {x y u v u' v' : ℝ → Rough H}
    {W W' : Type} [m : MeasurableSpace W] [m' : MeasurableSpace W']
    {P : Measure W} {R : Measure W'} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {𝓕 : Filtration ℝ m} {𝓖 : Filtration ℝ m'} {Y : FieldVersions H W} {Y' : FieldVersions H W'}
    {G L : W × ℝ → Rough H} {G' L' : W' × ℝ → Rough H}

namespace WindowSolution
variable {B : RealMode → ℝ → W → ℝ} {B' : RealMode → ℝ → W' → ℝ}
    (h : WindowSolution P 𝓕 Y M a d ν A χ T G L)
    (h' : WindowSolution R 𝓖 Y' M a d ν A χ T G' L')
    (ht : 0 ≤ T)

include h ht
open TopologicalSpace

theorem pathwise {Y' : FieldVersions H W} {G' L' : W × ℝ → Rough H}
    {𝓖 : Filtration ℝ m}
    (g : WindowSolution P 𝓖 Y' M a d ν A χ T G' L')
    (hν : 0 < ν) (h0 : Y.initial =ᵐ[P] Y'.initial)
    (hn : ∀ i t, t ∈ Icc 0 T →
      processMP Y L ν A χ (probe i) t =ᵐ[P] processMP Y' L' ν A χ (probe i) t) :
    ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, ∀ s : ℝ, ∀ hs : 0 < s, Y.field hs t w = Y'.field hs t w := by
  obtain ⟨ψ,hψ,h₁,h₂⟩ := h.common g
  haveI : Nonempty (Window T) := ⟨⟨0,le_rfl,ht⟩⟩
  let z := denseSeq (Window T)
  have he (i : RealMode) (n : ℕ) := hn i (z n) (z n).property
  filter_upwards [h.full ht h₁,g.full ht h₂,observed ht h₁ z,observed ht h₂ z,h0,
    ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with w hw hw' ho ho' hz he' t hu s hs
  have heq : sample T Y w = sample T Y' w := by
    apply compatible_inj ht (A := A) hν hψ (denseRange_denseSeq (Window T)) hw hw'
    rw [ho,ho',hz]
    exact Prod.ext rfl (funext fun i => funext (he' i))
  apply coeff_injective H _
  rw [← trace_coeff _ _ hu.1 hs,← trace_coeff Y' _ hu.1 hs,← sample_on ht _ _ hu,
    ← sample_on ht Y' _ hu,heq]

section
variable [MeasurableSpace (Paths H T)] [BorelSpace (Paths H T)]

omit h [IsProbabilityMeasure P] in
theorem input_map (he : Prepared P Y G L T (wickScale a d ν) χ φ)
    (hb : DiagonalBracket P 𝓕 T B (fun i => 1/(a*d^2)*rate i))
    (hn : DrivenBy P Y L ν A χ T B) (z : ℕ → Window T) :
    (P.map (sample T Y)).map (observations ht H (wickScale a d ν) ν A χ φ z) =
      (P.map fun w => (Y.initial w,DiagonalBracket.paths T B w)).map
        (fun p => (p.1,fun i n => p.2 i (z n))) := by
  have hm : Measurable (fun p : Spectrum × (RealMode → Window T → ℝ) =>
      (p.1,fun i n => p.2 i (z n))) :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun n =>
      (measurable_pi_apply (z n)).comp ((measurable_pi_apply i).comp measurable_snd))
  rw [Measure.map_map (observation_meas ht _ _ _ _ _ _) (sample_meas ht Y),
    Measure.map_map hm (Y.initial_meas.prodMk hb.paths_meas)]
  apply Measure.map_congr
  filter_upwards [observed ht he z,hn] with w hw hw'
  exact hw.trans (Prod.ext rfl (funext fun i => funext fun j =>
    (hw' i _ (z j).property).symm))

include h' in
theorem same_trace (hν : 0 < ν) (h0 : P.map Y.initial = R.map Y'.initial) :
    P.map (sample T Y) = R.map (sample T Y') := by
  haveI : Nonempty (Window T) := ⟨⟨0,le_rfl,ht⟩⟩
  let z := denseSeq (Window T)
  obtain ⟨ψ,hψ,h₁,h₂⟩ := h.common h'
  obtain ⟨N,hb,hn⟩ := h.drivers
  obtain ⟨N',hb',hn'⟩ := h'.drivers
  have hv := compatible_meas (H := H) ht M (wickScale a d ν) χ ψ
  apply recover_law hv (observation_meas ht _ ν A χ _ z)
    (compatible_inj ht hν hψ (denseRange_denseSeq _))
    ((ae_map_iff (sample_meas ht Y).aemeasurable hv).mpr (h.full ht h₁))
    ((ae_map_iff (sample_meas ht Y').aemeasurable hv).mpr (h'.full ht h₂))
  rw [input_map ht h₁ hb hn,input_map ht h₂ hb' hn',hb.inputs_same hb' h.start h'.start h0]

end

include h' in
theorem same_path (hν : 0 < ν) (h0 : P.map Y.initial = R.map Y'.initial) {s : ℝ} (hs : 0 < s) :
    P.map (Y.path hs T) = R.map (Y'.path hs T) := by
  letI : MeasurableSpace (Paths H T) := borel _
  letI : BorelSpace (Paths H T) := ⟨rfl⟩
  have he := h.same_trace h' ht hν h0
  have hl := congrArg (Measure.map DPath.ofContinuous) he
  rw [Measure.map_map DPath.continuous_ofContinuous.measurable (sample_meas ht Y),
    Measure.map_map DPath.continuous_ofContinuous.measurable (sample_meas ht Y')] at hl
  exact FieldVersions.same_path rough_pos hs ht (Y := Y) (Y' := Y') hl

end WindowSolution
end Kawasaki.Comparison
