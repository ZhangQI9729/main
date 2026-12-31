import Kawasaki.ConstantProbe

/-! The conservation statement after def:martingale follows from the identities alone on a common event. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}

open TopologicalSpace
open scoped ComplexConjugate

theorem LinearBracket.vanish {N : ℝ → W → ℝ} (h : LinearBracket P 𝓕 T N N 0)
    (ht : 0 ≤ T) : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, N t w = 0 := by
  haveI : Nonempty (Window T) := ⟨⟨0,le_rfl,ht⟩⟩
  let u := denseSeq (Window T)
  have hx (t : Window T) : ∀ᵐ w ∂P, N t w = 0 := by
    have hi := h.mixed t.property.1 le_rfl t.property.2
    rw [mul_zero] at hi
    simp_rw [← sq] at hi
    have he := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ => sq_nonneg _) (h.left.square _ t.property)).mp hi
    filter_upwards [he] with w hw
    exact sq_eq_zero_iff.mp hw
  filter_upwards [h.left.cont,ae_all_iff.mpr (fun i => hx (u i))] with w hw hu t ht'
  have he : (fun t : Window T => N t w) = fun _ => (0:ℝ) :=
    (denseRange_denseSeq _).equalizer (continuousOn_iff_continuous_restrict.mp hw)
      continuous_const (funext hu)
  exact congrFun he ⟨t,ht'⟩

theorem DualIdentities.conservation (h : DualIdentities P 𝓕 D L a d ν A χ T)
    (ht : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, ((D t w).eval (basis 0)).re = ((D 0 w).eval (basis 0)).re := by
  obtain ⟨N,hn,hb⟩ := h.brackets
  have hu := hb Probe.one Probe.one
  rw [Probe.energy_one] at hu
  filter_upwards [hn Probe.one,hu.vanish ht] with w hw hz t hu
  have hg := hw t hu
  rw [hz _ hu,Probe.mp_one] at hg
  exact sub_eq_zero.mp hg.symm

theorem DualIdentities.preserves_mass (h : DualIdentities P 𝓕 D L a d ν A χ T)
    (ht : 0 ≤ T) (hr : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, (D t w).real)
    (h0 : ∀ᵐ w ∂P, (D 0 w).eval (basis 0) = (M:ℂ)) :
    ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, (D t w).eval (basis 0) = (M:ℂ) := by
  filter_upwards [h.conservation ht,hr,h0] with w hw hr' hm t hu
  have he := hr' t hu (basis 0) (basis 0) (fun x => by simp [basis_zero])
  apply Complex.ext
  · rw [hw _ hu,hm]
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  rw [Complex.ofReal_im]
  linarith

end Kawasaki

