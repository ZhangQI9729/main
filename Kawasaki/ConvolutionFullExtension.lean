import Kawasaki.ConvolutionExtension

/-! An independent extension of the original noise on a single event for all coordinates and all times in the window. -/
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

open TopologicalSpace Energy

omit [IsProbabilityMeasure P] in
theorem all_coordinates {S : Set ℝ} [Nonempty S]
    {F : RealMode → ℝ → Ω → ℝ}
    (he : ∀ i t, t ∈ S → B i t =ᵐ[P] F i t)
    (hb : ∀ᵐ w ∂P, ∀ i, ContinuousOn (fun t => B i t w) S)
    (hf : ∀ᵐ w ∂P, ∀ i, ContinuousOn (fun t => F i t w) S) :
    ∀ᵐ w ∂P, ∀ i t, t ∈ S → B i t w = F i t w := by
  have h (i) := ae_all_iff.mpr (fun j => he i _ (denseSeq S j).property)
  filter_upwards [ae_all_iff.mpr h,hb,hf] with w hw h₁ h₂ i t ht
  exact congrFun ((denseRange_denseSeq S).equalizer
    (continuousOn_iff_continuous_restrict.mp (h₁ i))
    (continuousOn_iff_continuous_restrict.mp (h₂ i)) (funext (hw i))) ⟨t,ht⟩

theorem full_extension (ha : 0 < a) (hd : 0 < d) (ht : 0 ≤ T)
    (hg : DiagonalBracket Q 𝓕 T G (fun i => 1/(a*d^2)*rate i))
    (ξ : Isonormal P SpaceTime) :
    ∃ (B : RealMode → ℝ → W × Ω → ℝ) (R : RealMode → ℝ → Ω → ℝ),
      TwoSided (Q.prod P) B ∧ TwoSided P R ∧
      ∀ᵐ z ∂Q.prod P, (∀ i t, t ≤ 0 → B i t z = R i t z.2) ∧
        (∀ i t, t ∈ Icc 0 T → scaled B a d i t z = G i t z.1) ∧
        noisePath ht (scaled B a d) z = noisePath ht G z.1 := by
  let c i := (OU.amplitude a d i)⁻¹
  let U i := c i • G i
  have hu : DiagonalBracket Q 𝓕 T U (fun _ => 1) := by
    have he : (fun i => c i ^ 2 * (1/(a*d^2) * rate i)) = fun _ => 1 := by
      funext i
      rw [← OU.amplitude_sq ha hd,← mul_pow,show c i * OU.amplitude a d i = 1
        from inv_mul_cancel₀ (OU.amplitude_pos ha hd i).ne',one_pow]
    rw [← he]
    exact hg.scale c
  obtain ⟨B,R,hb,hr,hg',hr'⟩ := extend_coordinates ha hd ht hu ξ
  haveI : Nonempty (Icc 0 T) := ⟨⟨0,le_rfl,ht⟩⟩
  haveI : Nonempty (Iic (0:ℝ)) := ⟨⟨0,mem_Iic.mpr le_rfl⟩⟩
  have hp := all_coordinates (P := Q.prod P) (B := B) (S := Iic 0) (F := fun i t z => R i t z.2) hr'
    (ae_of_all _ fun w i => (hb.continuous i w).continuousOn)
    (ae_of_all _ fun w i => (hr.continuous i w.2).continuousOn)
  have hi := all_coordinates (P := Q.prod P) (B := B) (F := fun i t z => U i t z.1) hg'
    (ae_of_all _ fun w i => (hb.continuous i w).continuousOn)
    ((measurePreserving_fst (ν := P)).quasiMeasurePreserving.ae
      (ae_all_iff.mpr fun i => (hu.diag i).left.cont))
  refine ⟨B,R,hb,hr,?_⟩
  filter_upwards [hp,hi] with z hz hz'
  have hs (i t) (h : t ∈ Icc 0 T) : scaled B a d i t z = G i t z.1 := by
    rw [scaled,hz' i t h]
    exact mul_inv_cancel_left₀ (OU.amplitude_pos ha hd i).ne' _
  refine ⟨hz,hs,congrArg (collectNoise ht) ?_⟩
  exact funext fun i => funext fun t => hs i _ t.property

end Kawasaki.Convolution

