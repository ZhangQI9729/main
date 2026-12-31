import Kawasaki.TraceDynamics

/-! §2 p:unique(i). Equality in a common-noise coupling, at all
times on the window and all negative exponents simultaneously. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
variable {W W' : Type} [m : MeasurableSpace W] [m' : MeasurableSpace W']
    {P : Measure W} {P' : Measure W'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Y : FieldVersions H W} {Y' : FieldVersions H W'} {U V U' V' : WickMap H}
    {T M d : ℝ} {φ : ℕ → ℕ} {r : ℕ}

open TopologicalSpace RealMode

theorem match_dense {x y u₁ u₂ v₁ v₂ : ℝ → Rough H}
    (h : Regular T D φ x u₁ v₁) (h' : Regular T D φ y u₂ v₂)
    (ht : 0 ≤ T) (hz : x 0 = y 0) {z : ℕ → Window T} (hd : DenseRange z)
    (he : ∀ i j, obs ν A χ i x v₁ (z j) = obs ν A χ i y v₂ (z j)) :
    Matching ν A χ T x y v₁ v₂ := by
  refine ⟨hz,fun i t hu => ?_⟩
  have hh := hd.equalizer (continuousOn_iff_continuous_restrict.mp (obs_cont h ν A χ i ht))
    (continuousOn_iff_continuous_restrict.mp (obs_cont h' ν A χ i ht)) (funext (he i))
  exact congrFun hh ⟨t,hu⟩

theorem critical_pathwise (H : Cutoff ρ) (M a d A : ℝ) (hν : 0 < ν) (hc : χ ≠ 0) :
    PathwiseField H M a d ν A χ := by
  intro W m P hp Y Y' U V U' V' h h' h0 T ht hb
  obtain ⟨φ,hφ,he,he'⟩ := common_wick h h' hc ht
  haveI : Nonempty (Window T) := ⟨⟨0,le_rfl,ht⟩⟩
  let z := denseSeq (Window T)
  have hu (i : RealMode) (n : ℕ) := hb (probe i) (z n) (z n).property
  filter_upwards [trace_regular h hc ht he,trace_regular h' hc ht he',h0,
    trace_mass h T,trace_mass h' T,ae_all_iff.mpr fun i => ae_all_iff.mpr (hu i)]
    with w hw hw' hz hm hm' hN t hmem s hs
  have heq : trace Y w 0 = trace Y' w 0 := by
    apply coeff_injective H roughOrder
    rw [trace_coeff Y w le_rfl zero_lt_one,trace_coeff Y' w le_rfl zero_lt_one]
    exact hz
  have hmch : Matching ν A χ T (trace Y w) (trace Y' w) (evaluation Y V w) (evaluation Y' V' w) :=
    match_dense hw hw' ht heq (denseRange_denseSeq _) fun i j => by
      rw [obs_trace,obs_trace]; exact hN i j
  have hh := matching_paths hν ht hφ hw hw' hm hm' hmch t hmem
  apply coeff_injective H _
  rw [← trace_coeff Y w hmem.1 hs,← trace_coeff Y' w hmem.1 hs,hh]

end Kawasaki.Comparison

