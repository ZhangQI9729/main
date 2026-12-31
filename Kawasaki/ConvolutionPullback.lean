import Kawasaki.ConvolutionNoiseLaw
import Kawasaki.NoiseExtension

/-! Transfer the joint law of an arbitrary array of isonormal evaluations to a prescribed realization. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode JumpSystem
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν} {B : RealMode → ℝ → Ω → ℝ}
  {ρ : Plane → ℝ} {H : Cutoff ρ} {X : Ω → ℝ → RealMode → ℝ}
  {Z : Ω → C(Window T,Spectrum)}

open Submodule Isonormal
variable {W : Type} [m : MeasurableSpace W] {Q : Measure W} [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ m} {G : RealMode → ℝ → W → ℝ} {ι : Type}
  {μ : Measure (ι → ℝ)} {Y : W → ι → ℝ} {L : Ω → ι → ℝ} {z : ι → SpaceTime}

omit [IsProbabilityMeasure Q] in
theorem pulled_normal (hy : MeasurePreserving Y Q μ) (g : Lp ℝ 2 μ) :
    NormalWave (Lp.compMeasurePreservingₗᵢ ℝ Y hy g) ↔ NormalWave g := by
  have he : transformOne (Lp.compMeasurePreservingₗᵢ ℝ Y hy g) = transformOne g := by
    have hh : AEStronglyMeasurable (fun x => charWave (g x)) (Q.map Y) :=
      (charWave_cont.measurable.comp (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable
    have hi := integral_map hy.measurable.aemeasurable hh
    rw [hy.map_eq] at hi
    refine Eq.trans (integral_congr_ae ?_) hi.symm
    filter_upwards [Lp.coeFn_compMeasurePreserving g hy] with w hw
    exact congrArg charWave hw
  rw [NormalWave,NormalWave,he,LinearIsometry.norm_map]

omit [IsProbabilityMeasure P] in
theorem copy_array (ξ : Isonormal P SpaceTime) (hl : Measurable L) (hy : Measurable Y)
    (he : Q.map Y = P.map L) (h : ∀ i, (fun w => L w i) =ᵐ[P] ξ.action (z i)) :
    ∃ η : Isonormal Q (generated z), ∀ i,
      (fun w => Y w i) =ᵐ[Q] η.action (generator z i) := by
  let μ := P.map L
  have hp : MeasurePreserving L P μ := ⟨hl,rfl⟩
  have hq : MeasurePreserving Y Q μ := ⟨hy,he⟩
  have hi (i : ι) : MemLp (fun y : ι → ℝ => y i) 2 μ :=
    (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hl.aemeasurable).mpr
      ((Lp.memLp (ξ.action (z i))).ae_eq (h i).symm)
  let e (i : ι) := (hi i).toLp _
  let A := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ L hp
  let D := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ Y hq
  have hh (i) : A (e i) = ξ.action (z i) :=
    Lp.ext (by
      filter_upwards [Lp.coeFn_compMeasurePreserving (e i) hp,
        hp.quasiMeasurePreserving.ae (hi i).coeFn_toLp,h i] with w h1 h2 h3
      exact h1.trans (h2.trans h3))
  have hc (i j) : inner ℝ (generator z i) (generator z j) = inner ℝ (D (e i)) (D (e j)) := by
    change inner ℝ (z i) (z j) = _
    rw [D.inner_map_map,← A.inner_map_map,hh,hh,LinearIsometry.inner_map_map]
  have hg (S : Finset ι) (c : ι → ℝ) : NormalWave (∑ i ∈ S, c i • D (e i)) := by
    simp_rw [← map_smul,← map_sum]
    apply (pulled_normal hq _).mpr
    apply (pulled_normal hp _).mp
    change NormalWave (A _)
    simp_rw [map_sum,map_smul,hh,← map_smul,← map_sum]
    exact ξ.normal _
  haveI : CompleteSpace (generated z) :=
    (span ℝ (range z)).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨η,hη⟩ := Isonormal.of_gram hc (generated_dense z) hg
  refine ⟨η,fun i => ?_⟩
  rw [hη]
  exact ((Lp.coeFn_compMeasurePreserving (e i) hq).trans
    (hq.quasiMeasurePreserving.ae (hi i).coeFn_toLp)).symm

end Kawasaki.Convolution

