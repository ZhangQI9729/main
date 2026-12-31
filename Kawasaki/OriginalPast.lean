import Kawasaki.AugmentedPast

/-! Removing the augmentation preserves continuous adapted versions, simultaneously at all times. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} {𝓕 : Filtration ℝ m}
    {T t : ℝ} {f : W → ℝ} {A : ℝ → W → ℝ}

theorem augmentedPast.original (h : Measurable[augmentedPast P 𝓕 t] f) :
    ∃ g : W → ℝ, Measurable[𝓕 t] g ∧ g =ᵐ[P] f := by
  classical
  let e (x : ℝ) (q : ℚ) : ℝ := if x < q then 1 else 0
  have he : MeasurableEmbedding e := by
    have h₀ : Measurable e :=
      measurable_pi_lambda _ fun q => Measurable.ite measurableSet_Iio measurable_const measurable_const
    apply h₀.measurableEmbedding
    intro x y hxy
    rcases lt_trichotomy x y with hu|hu|hu
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hu
      simpa [e,hq,hq'.not_gt] using congrFun hxy q
    · exact hu
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hu
    simpa [e,hq,hq'.not_gt] using congrFun hxy q
  choose S hm hu using fun q : ℚ => (h (measurableSet_Iio (a := (q:ℝ)))).2
  let G (w : W) (q : ℚ) := if w ∈ S q then (1:ℝ) else 0
  have hg : Measurable[𝓕 t] G := by
    letI := 𝓕 t
    exact measurable_pi_lambda G fun q => Measurable.ite (hm q) measurable_const measurable_const
  refine ⟨he.invFun ∘ G,he.measurable_invFun.comp hg,?_⟩
  filter_upwards [ae_all_iff.mpr hu] with w hw
  have hw' : G w = e (f w) := by
    funext q
    have heq : (f w < (q:ℝ)) = (w ∈ S q) := hw q
    simp only [G,e,heq]
  exact (congrArg he.invFun hw').trans (he.leftInverse_invFun _)

end Kawasaki

