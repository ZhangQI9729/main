import Kawasaki.SteinTransform

/-! Every finite Fourier projection of the equilibrium marginal
satisfies the transform identities with the same ambient correction. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M D s K : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

variable {ι : Type} [Fintype ι] {j : ι → RealMode}

theorem field_stein (h : StationarySolution P Y M a d ν A χ U V)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hj : Function.Injective j) :
    Stein (P.map (Y.field zero_lt_one 0)) (fun z => coordinates H (-1) z ∘ j)
      (weight (wickScale a d ν) ∘ j) (correction V a d A χ ∘ j) := by
  let μ := P.map (Y.field zero_lt_one 0)
  haveI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (Y.measurable zero_lt_one 0).aemeasurable
  have hx : Measurable (fun z => coordinates H (-1) z ∘ j) :=
    measurable_pi_lambda _ fun i => ((probe (j i)).view_cont _ _).measurable
  have hp (i) := RealMode.weight_pos (Wick.scale_pos ha hd hν) (j i)
  refine ⟨hp,hx,fun i => (correction_lp h (j i)).1,fun i => coord_lp h (j i) _ (by norm_num),
    fun i => (correction_lp h (j i)).2 _ (by norm_num),?_⟩
  intro θ i
  have hi := (coord_lp h (j i)).integrable
  have hg := (correction_lp h (j i)).2.integrable
  have hs : Integrable (score V a d ν A χ (j i)) μ := (hi.div_const _).add hg
  apply split_score hx (hp i) hi hg (S := score V a d ν A χ (j i)) (fun z => rfl)
  apply trig_identity hx hs
  · have he := reversal_ibp h ha hd j (j i) (cos_test θ)
    simp only [trig_derivative hasDerivAt_cos θ _ hj] at he
    exact he
  have he := reversal_ibp h ha hd j (j i) (sin_test θ)
  simp only [trig_derivative hasDerivAt_sin θ _ hj] at he
  exact he

end Kawasaki.Reversal
