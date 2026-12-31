import Kawasaki.NoiseBracket

/-! §6 l:conservative-noise, converse. Construct the adapted
continuous versions from the Wick convergence and the field paths.
White noise can live on a filtered extension. -/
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

def RepresentsMP (π : D → W) (ξ : Isonormal Q SpaceTime) (Y : FieldVersions H W)
    (V : WickMap H) (a d ν A χ : ℝ) :=
  ∀ (p : Probe) (t : ℝ≥0), ∀ᵐ z ∂Q, fieldMP Y V ν A χ p t.val (π z) =
    sigmaStar a d * ξ.action (p.direction t) z

namespace FilteredNoise
variable (h : FilteredNoise P Y.history π ξ)
    (hξ : RepresentsMP π ξ Y V a d ν A χ)
    (hw : χ ≠ 0 → SolutionWick P Y (wickScale a d ν) 3 V)
    (hT : 0 ≤ T)
include h hξ hw hT

omit [IsProbabilityMeasure Q] in
theorem received (p : Probe) :
    ∃ M, ReceivedNoise P Y.history π ξ a d T p M ∧
      ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, M t w = fieldMP Y V ν A χ p t w := by
  have hv : RemoveDrift P (Y.state zero_lt_one) (fun t w => V (Y.state zero_lt_one t w))
      (wickScale a d ν) ν A χ T := by
    by_cases hc : χ = 0
    · rw [hc]; exact remove_linear _ _ _ _ _ _
    exact (hw hc).removeDrift hT _ _ _
  obtain ⟨B,hB⟩ := (hv p).version Y.history (fun _ => integrated_start _ _)
    (fun j _ ht => integrated_adapted (Y := Y.state zero_lt_one)
      (fun r => Y.measurable _ (max 0 r)) (fun w => (Y.state_cont _ w).continuousOn)
      (p.cut_cont _ _ _ _ _ _ j).measurable ht.1)
    (fun j => integrated_cont (Y := Y.state zero_lt_one)
      (fun w => (Y.state_cont _ w).continuousOn) (p.cut_cont _ _ _ _ _ _ j) hT)
  let M := fluctuation (Y.state zero_lt_one) (p.view H (-1)) B
  have he : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, M t w = fieldMP Y V ν A χ p t w := by
    filter_upwards [hB.equal] with w hw' t ht
    rw [fieldMP,Probe.mp,fluctuation]
    change _ - _ - B t w = _
    rw [hw' t ht]
  refine ⟨M,⟨h,?_,?_,?_,?_⟩,he⟩
  · ext; simp [M,fluctuation,hB.zero]
  · intro t ht
    have ht' := (Y.adapted zero_lt_one t).measurable
    have h0 := (Y.adapted zero_lt_one 0).measurable.mono (Y.history.mono ht.1) le_rfl
    have hc := (p.view_cont H (-1)).measurable
    exact ((hc.comp ht').sub (hc.comp h0)).sub (hB.adapted t ht)
  · filter_upwards [hB.cont] with w hw'
    exact (((p.view_cont H (-1)).comp (Y.state_cont zero_lt_one w)).continuousOn.sub
      continuousOn_const).sub hw'
  · intro t ht
    let r : ℝ≥0 := ⟨t,ht.1⟩
    have hr : t.toNNReal = r := Subtype.ext (Real.coe_toNNReal t ht.1)
    rw [Probe.signal,hr,map_smul]
    filter_upwards [h.projection.quasiMeasurePreserving.ae he,hξ p r,
      Lp.coeFn_smul (sigmaStar a d) (ξ.action (p.direction r))] with z hz hz' hs'
    exact (hz t ht).trans (hz'.trans hs'.symm)

theorem identities (ha : 0 < a) (hd : 0 < d) :
    MartingaleIdentities P Y.history (Y.state zero_lt_one)
      (fun t w => V (Y.state zero_lt_one t w)) a d ν A χ T := by
  choose N hN he using h.received hξ hw hT
  exact ⟨N,he,fun p q => (hN p).bracket (hN q) ha hd hT⟩

end FilteredNoise

theorem FieldSolution.of_white_noise (h : FilteredNoise P Y.history π ξ)
    (hξ : RepresentsMP π ξ Y V a d ν A χ) (ha : 0 < a) (hd : 0 < d)
    (hm : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → ∀ s : ℝ, ∀ hs : 0 < s,
      coeff H (-s) (Y.field hs t w) 0 = (m₀:ℂ) ∧ RealSpectrum (coeff H (-s) (Y.field hs t w)))
    (hw : χ ≠ 0 → Measurable U ∧ Measurable V ∧
      SolutionWick P Y (wickScale a d ν) 2 U ∧ SolutionWick P Y (wickScale a d ν) 3 V) :
    FieldSolution P Y m₀ a d ν A χ U V :=
  ⟨fun _ hs => Y.adapted hs,hm,hw,fun _ hT => h.identities hξ (fun hc => (hw hc).2.2.2) hT ha hd⟩

end Kawasaki
