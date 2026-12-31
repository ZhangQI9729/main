import Kawasaki.Manuscript

/-! Initial fields under continuous bounded log-density weights, including convergence of entropy. -/
open MeasureTheory InformationTheory Filter Set
open Real (exp exp_pos exp_le_exp)
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace Kawasaki
variable {a d b M ν A χ : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ}
    {q : ∀ n, ProbabilityMeasure (Config (Grid (size n)))}
    {D : ProbabilityMeasure TorusDist} {Φ : ProbabilityMeasure Spectrum}

theorem InitialDistributions.weighted (h : InitialDistributions q K d b D) (g : TorusDist →ᵇ ℝ) :
    let X n := TorusDist.grid (K n) d b
    ∃ (π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))) (πD : ProbabilityMeasure TorusDist), (∀ n, (π n : Measure (Config (Grid (size n)))) =
        (q n).toMeasure.tilted (g ∘ X n)) ∧
      (πD : Measure TorusDist) = D.toMeasure.tilted g ∧
      EntropyBound q π ∧ InitialDistributions π K d b πD ∧
      Tendsto (fun n => klDiv (π n).toMeasure (q n).toMeasure) atTop
        (𝓝 (klDiv πD.toMeasure D.toMeasure)) := by
  intro X
  have hg : BddTest (⇑g) :=
    ⟨g.continuous.measurable,‖g‖,fun w => by simpa using g.norm_coe_le_norm w⟩
  have hG (n) : BddTest (g ∘ X n) :=
    ⟨hg.1.comp (h.meas n),‖g‖,fun w => by simpa using g.norm_coe_le_norm (X n w)⟩
  let π n := tiltLaw (q n) _ (hG n)
  let πD := tiltLaw D _ hg
  let eg := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => exp (g x))
    g.continuous.rexp (exp ‖g‖) (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans (g.norm_coe_le_norm x)))
  have hz := (integral_exp_pos (hg.integrable D.toMeasure).2).ne'
  have hn := h.integral eg
  have ht : Tendsto (fun n => klDiv (π n).toMeasure (q n).toMeasure) atTop
      (𝓝 (klDiv πD.toMeasure D.toMeasure)) := by
    simp only [π,πD,tilt_entropy]
    exact ENNReal.tendsto_ofReal (((h.integral (eg * g)).div hn hz).sub (hn.log hz))
  refine ⟨π,πD,fun n => rfl,rfl,?_,⟨h.meas,measurable_id,?_⟩,ht⟩
  · have hfin : klDiv πD.toMeasure D.toMeasure ≠ ∞ := by
      rw [show πD = tiltLaw D _ hg from rfl,tilt_entropy]
      exact ENNReal.ofReal_ne_top
    obtain ⟨C,hC⟩ := ((ENNReal.tendsto_toReal hfin).comp ht).bddAbove_range
    refine ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,fun n => ?_⟩
    have hf : klDiv (π n).toMeasure (q n).toMeasure ≠ ∞ := by
      rw [show π n = tiltLaw (q n) _ (hG n) from rfl,tilt_entropy]
      exact ENNReal.ofReal_ne_top
    exact (ENNReal.ofReal_toReal hf).symm.le.trans (ENNReal.ofReal_le_ofReal (hC ⟨n,rfl⟩))
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro v
  change Tendsto (fun n => ∫ x, v x ∂(π n).toMeasure.map (X n)) atTop
    (𝓝 (∫ x, v x ∂πD.toMeasure.map id))
  rw [Measure.map_id]
  have he (n) := integral_map (μ := (π n).toMeasure) (h.meas n).aemeasurable
    v.continuous.aestronglyMeasurable
  simp only [X,he,π,πD,tilt_integral]
  exact (h.integral (eg * v)).div hn hz

end Kawasaki

