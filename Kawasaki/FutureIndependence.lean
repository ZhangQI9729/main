import Kawasaki.FactorIndependence
import Kawasaki.FutureDirections

/-! It suffices to verify the restricted Fourier identity at each
future vector field. The joint statement follows from linearity. -/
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

theorem AfterTime.sum (x : ι → SpaceTime) (hx : ∀ i, AfterTime s (x i)) (S : Finset ι)
    (c : ι → ℝ) : AfterTime s (∑ i ∈ S, c i • x i) := by
  have he := lp_sum_rep x (fun i z => x i z) (fun _ => ae_of_all _ fun _ => rfl) S c
  filter_upwards [he,ae_ball_iff (S := (↑S : Set ι)) S.countable_toSet |>.mpr (fun i _ => hx i)]
    with z hz hz' hs
  rw [hz]
  exact Finset.sum_eq_zero fun i hi => by rw [hz' i hi hs,mul_zero]

omit [IsProbabilityMeasure P] in
theorem FilteredNoise.of_wave (hπ : MeasurePreserving π Q P)
    (h : ∀ (s : ℝ≥0) (A : Set W), MeasurableSet[𝓕 s.val] A →
      ∀ x : SpaceTime, AfterTime s.val x → WaveFactor Q (π ⁻¹' A) (ξ.action x)) :
    FilteredNoise P 𝓕 π ξ where
  projection := hπ
  independent s hs := by
    have hle : MeasurableSpace.comap π (𝓕 s) ≤ mD :=
      (MeasurableSpace.comap_mono (𝓕.le s)).trans hπ.measurable.comap_le
    apply WaveFactor.independent (X := fun x : {x : SpaceTime // AfterTime s x} =>
      (ξ.action x.val : D → ℝ)) (fun _ => (Lp.stronglyMeasurable _).measurable) hle
    intro A hA S u
    obtain ⟨U,hU,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    let x (i : S) := i.val.val
    have he := h ⟨s,hs⟩ U hU _ (AfterTime.sum x (fun i => i.val.property) Finset.univ u)
    simp only [map_sum,map_smul] at he
    apply he.congr
    exact lp_sum_rep (fun i => ξ.action (x i)) (fun i z => ξ.action (x i) z)
      (fun _ => ae_of_all _ fun _ => rfl) Finset.univ u

end Kawasaki
