import Kawasaki.WeightedInitial

/-! Remark following thm:main. Positive bounded continuous functions of any finite collection of modes. -/
open MeasureTheory InformationTheory Filter Set
open Real (exp exp_pos exp_le_exp)
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace Kawasaki
variable {a d b M ν A χ : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ}
    {q : ∀ n, ProbabilityMeasure (Config (Grid (size n)))}
    {D : ProbabilityMeasure TorusDist} {Φ : ProbabilityMeasure Spectrum}

theorem EquilibriumConclusion.initial (h : EquilibriumConclusion K β ha b d q H M ν A χ Φ) :
    InitialDistributions q K d b (TorusDist.recover Φ) := by
  obtain ⟨W,m,Q,hQ,Y,U,V,_,_,_,_,_,_,hi,_,hl⟩ := h
  have he : WeakLimit (Ω := fun n => Config (Grid (size n))) (fun n => (q n).toMeasure)
      (fun n => TorusDist.grid (K n) d b) Q Y.initialDist := by
    refine (hl 1 zero_lt_one).mapping (TorusDist.fromLittle H 1)
      (fun n => measurable_of_finite _) Y.initialDist_meas
      (Eventually.of_forall fun n => ae_of_all _ fun w => ?_) (ae_of_all _ fun _ => rfl)
      (ae_of_all _ fun _ => (TorusDist.little_cont H zero_le_one).continuousAt)
    exact congrArg TorusDist.fromModes (extendField_fourier H (-1) ((K n).gridX d b w)).symm
  refine ⟨he.meas,measurable_id,?_⟩
  have he' : probLaw Q he.limit =
      probLaw (TorusDist.recover Φ).toMeasure (measurable_id (α := TorusDist)) :=
    ProbabilityMeasure.toMeasure_injective (hi.trans Measure.map_id.symm)
  exact he' ▸ he.tendsto

theorem EquilibriumConclusion.cylinder (h : EquilibriumConclusion K β ha b d q H M ν A χ Φ)
    (S : Finset Frequency) (f : (↥S → ℂ) → ℝ) (hf : Continuous f)
    {l u : ℝ} (hl : 0 < l) (hb : ∀ x, l ≤ f x ∧ f x ≤ u) :
    let F n σ := f (S.restrict (gridSpectrum (K n) d b σ))
    let G x := f (S.restrict (TorusDist.modes x))
    let D := TorusDist.recover Φ
    ∃ (π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))) (πD : ProbabilityMeasure TorusDist),
      (∀ n, (π n).toMeasure = (q n).toMeasure.withDensity
        (fun σ => ENNReal.ofReal (F n σ / ∫ τ, F n τ ∂(q n).toMeasure))) ∧
      πD.toMeasure = D.toMeasure.withDensity
        (fun x => ENNReal.ofReal (G x / ∫ z, G z ∂D.toMeasure)) ∧
      EntropyBound q π ∧ InitialDistributions π K d b πD ∧
      Tendsto (fun n => klDiv (π n).toMeasure (q n).toMeasure) atTop
        (𝓝 (klDiv πD.toMeasure D.toMeasure)) := by
  intro F G D
  have hp (x) : 0 < G x := hl.trans_le (hb _).1
  have hc : Continuous G := hf.comp (continuous_pi fun k =>
    (continuous_apply (k : Frequency)).comp TorusDist.modes_cont)
  let g := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.log (G x))
    (hc.log (fun x => (hp x).ne')) (max |Real.log l| |Real.log u|) (fun x => by
      rw [Real.norm_eq_abs,abs_le]
      constructor
      · exact le_trans (neg_le_neg (le_max_left _ _))
          ((neg_abs_le _).trans (Real.log_le_log hl (hb _).1))
      exact (Real.log_le_log (hp x) (hb _).2).trans
        ((le_abs_self _).trans (le_max_right _ _)))
  obtain ⟨π,πD,hπ,hD,he,hi,ht⟩ := h.initial.weighted g
  have hg (x) : exp (g x) = G x := Real.exp_log (hp x)
  refine ⟨π,πD,?_,?_,he,hi,ht⟩
  · intro n
    rw [hπ n,Measure.tilted]
    simp only [Function.comp_apply,hg,G,TorusDist.modes_grid,F]
  rw [hD,Measure.tilted]
  simp only [hg,D]

end Kawasaki

