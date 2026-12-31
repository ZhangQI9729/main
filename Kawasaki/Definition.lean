import Kawasaki.StateVersion
import Kawasaki.NaturalBracket

/-! def:martingale with arbitrary filtration and spacetime Wick powers.
Its reduction to FieldSolution preserves the path and all the driving
martingales up to indistinguishability, on the original probability space. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}
    {a d ν A χ M D T t : ℝ} {r : ℕ}
    {G G' : W × ℝ → Little H (-(1/8))}

variable {𝓕 : Filtration ℝ m}

structure MartingaleSolution (P : Measure W) (𝓕 : Filtration ℝ m)
    (Y : FieldVersions H W) (M a d ν A χ : ℝ) (G G' : W × ℝ → Little H (-(1/8))) : Prop where
  adapted : ∀ t, 0 ≤ t → Measurable[𝓕 t] (Y.field zero_lt_one t)
  mass : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → ∀ s : ℝ, ∀ hs : 0 < s,
    coeff H (-s) (Y.field hs t w) 0 = (M:ℂ) ∧ RealSpectrum (coeff H (-s) (Y.field hs t w))
  wick : χ ≠ 0 → ProcessWick P Y (wickScale a d ν) 2 G ∧
    ProcessWick P Y (wickScale a d ν) 3 G'
  identities : ∀ T, 0 ≤ T → MartingaleIdentities P 𝓕 (Y.state zero_lt_one)
    (fun t w => G' (w,t)) a d ν A χ T

def processMP (Y : FieldVersions H W) (G : W × ℝ → Little H (-(1/8))) (ν A χ : ℝ)
    (p : Probe) := p.mp ν A χ (Y.state zero_lt_one) (fun t w => G (w,t))

omit [IsProbabilityMeasure P] in
theorem FieldSolution.martingaleSolution (h : FieldSolution P Y M a d ν A χ U V) :
    MartingaleSolution P Y.history Y M a d ν A χ (U ∘ Y.base) (V ∘ Y.base) := by
  refine ⟨fun t ht => ?_,h.mass,fun hc => ?_,h.identities⟩
  · rw [← Y.state_eq zero_lt_one ht]
    exact (h.adapted _ _ t).measurable
  obtain ⟨hu,hv,hu',hv'⟩ := h.wick hc
  exact ⟨⟨hu.comp (Y.joint _),hu'⟩,hv.comp (Y.joint _),hv'⟩

theorem MartingaleSolution.versions (h : MartingaleSolution P 𝓕 Y M a d ν A χ G G') :
    ∃ U V : WickMap H, (χ ≠ 0 → Measurable U ∧ Measurable V ∧
      SolutionWick P Y (wickScale a d ν) 2 U ∧ SolutionWick P Y (wickScale a d ν) 3 V) ∧
      ∀ T, 0 ≤ T → ∀ᵐ w ∂P, ∀ p t, t ∈ Icc 0 T →
        processMP Y G' ν A χ p t w = fieldMP Y V ν A χ p t w := by
  by_cases hc : χ = 0
  · refine ⟨0,0,fun hh => (hh hc).elim,fun T _ => ae_of_all _ fun w p t _ => ?_⟩
    simp only [hc,fieldMP,processMP,Probe.mp,fluctuation,Probe.drift,driftFunctional,
      driftTest,zero_mul,add_zero]
  obtain ⟨U,hu,hu',_⟩ := (h.wick hc).1.state_version
  obtain ⟨V,hv,hv',he⟩ := (h.wick hc).2.state_version
  refine ⟨U,V,fun _ => ⟨hu,hv,hu',hv'⟩,fun T ht => ?_⟩
  filter_upwards [he T ht] with w hw p t htm
  unfold processMP fieldMP Probe.mp fluctuation Probe.drift
  congr 1
  rw [intervalIntegral.integral_of_le htm.1,intervalIntegral.integral_of_le htm.1]
  apply integral_congr_ae
  filter_upwards [hw.filter_mono (ae_mono (Measure.restrict_mono
    (Ioc_subset_Ioc_right htm.2) le_rfl))] with u hu
  rw [hu]

theorem MartingaleSolution.toField (h : MartingaleSolution P 𝓕 Y M a d ν A χ G G') :
    ∃ U V, FieldSolution P Y M a d ν A χ U V ∧
      ∀ T, 0 ≤ T → ∀ᵐ w ∂P, ∀ p t, t ∈ Icc 0 T →
        processMP Y G' ν A χ p t w = fieldMP Y V ν A χ p t w := by
  obtain ⟨U,V,hw,he⟩ := h.versions
  refine ⟨U,V,⟨fun _ hs => Y.adapted hs,h.mass,hw,fun T ht => ?_⟩,he⟩
  obtain ⟨N,hN,hn⟩ := h.identities T ht
  have hl := FieldVersions.history_sub h.adapted
  have hm (p : Probe) (t) (hu : t ∈ Icc 0 T) :=
    fieldMP_adapted Y (fun hc => (hw hc).2.1) ν A p hu.1
  have hm' (p : Probe) (t) (hu : t ∈ Icc 0 T) :=
    (hm p t hu).mono (hl t hu.1) le_rfl
  have he' (p : Probe) :
      ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, N p t w = fieldMP Y V ν A χ p t w := by
    filter_upwards [hN p,he T ht] with w hw' he'' t hu
    exact (hw' _ hu).trans (he'' _ _ hu)
  have hz := fieldMP_zero Y V ν A χ
  exact ⟨fieldMP Y V ν A χ,fun _ => ae_of_all _ fun _ _ _ => rfl,
    fun p q => ((hn p q).transfer ht (hz _) (hm' p) (he' p) (hz _) (hm' q) (he' q)).smaller
      hl ht (hm p) (hm q)⟩

end Kawasaki
