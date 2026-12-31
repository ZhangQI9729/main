import Kawasaki.StableUniqueness
import Kawasaki.NoiseConverse

/-! The pathwise comparison uses the same noise at each test and
time, allowing separate null sets. This is implied by a common
isonormal driving noise. -/
open MeasureTheory Filter Set TopologicalSpace
open scoped NNReal
noncomputable section
namespace Kawasaki

def PathwiseField {ρ : Plane → ℝ} (H : Cutoff ρ) (M a d ν A χ : ℝ) :=
  ∀ {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y Y' : FieldVersions H W} {U V U' V' : WickMap H},
    FieldSolution P Y M a d ν A χ U V → FieldSolution P Y' M a d ν A χ U' V' →
    Y.initial =ᵐ[P] Y'.initial → ∀ T : ℝ, 0 ≤ T →
    (∀ p t, t ∈ Icc 0 T → fieldMP Y V ν A χ p t =ᵐ[P] fieldMP Y' V' ν A χ p t) →
    ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, ∀ s : ℝ, ∀ hs : 0 < s, Y.field hs t w = Y'.field hs t w

variable {a d ν A χ M : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}

theorem PathwiseField.white (h : PathwiseField H M a d ν A χ)
    {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y Y' : FieldVersions H W} {U V U' V' : WickMap H} {ξ : Isonormal P SpaceTime}
    (hy : FieldSolution P Y M a d ν A χ U V) (hy' : FieldSolution P Y' M a d ν A χ U' V')
    (h0 : Y.initial =ᵐ[P] Y'.initial)
    (hn : RepresentsMP id ξ Y V a d ν A χ) (hn' : RepresentsMP id ξ Y' V' a d ν A χ)
    (T : ℝ) (ht : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, ∀ s : ℝ, ∀ hs : 0 < s, Y.field hs t w = Y'.field hs t w := by
  apply h hy hy' h0 T ht
  intro p t hu
  filter_upwards [hn p ⟨t,hu.1⟩,hn' p ⟨t,hu.1⟩] with w hw hw'
  exact hw.trans hw'.symm

theorem OU.pathwise_field (H : Cutoff ρ) (M ν A : ℝ) (ha : 0 < a) (hd : 0 < d) :
    PathwiseField H M a d ν A 0 := by
  intro W m P hp Y Y' U V U' V' h h' h0 T ht hb
  obtain ⟨N,hN,he⟩ := h.martingales
  obtain ⟨N',hN',he'⟩ := h'.martingales
  apply pathwise h h' ha hd he he' h0
  intro i
  let p := RealMode.probe i
  haveI : Nonempty (Window T) := ⟨⟨0,le_rfl,ht⟩⟩
  let r := denseSeq (Window T)
  have hr (j : ℕ) : ∀ᵐ w ∂P, N p (r j) w = N' p (r j) w := by
    filter_upwards [he p,he' p,hb p (r j) (r j).property] with w hw hw' hw''
    exact (hw _ (r j).property.1).trans (hw''.trans (hw' _ (r j).property.1).symm)
  filter_upwards [ae_all_iff.mpr hr,(hN.bracket T ht p p).left.cont,
    (hN'.bracket T ht p p).left.cont] with w hw hc hc' t hu
  have heq : (fun s : Window T => N p s w) = fun s : Window T => N' p s w :=
    (denseRange_denseSeq _).equalizer (continuousOn_iff_continuous_restrict.mp hc)
      (continuousOn_iff_continuous_restrict.mp hc') (funext hw)
  exact congrArg (fun x : ℝ => (sigmaStar a d * Real.sqrt (RealMode.rate i))⁻¹*x)
    (congrFun heq ⟨t.val,t.property,hu⟩)

end Kawasaki
