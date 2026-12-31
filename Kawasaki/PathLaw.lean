import Kawasaki.SobolevPaths

/-! §8. Uniqueness on a single scale determines all continuous
field laws. The last step uses only the subsequence criterion. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W V : Type} [MeasurableSpace W] [MeasurableSpace V]
    {P : Measure W} {R : Measure V} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ∀ n, Ω n → E} {U : W → E} {Z : V → E}

theorem WeakLimit.law (hl : WeakLimit μ X P U) (hm : Measurable Z)
    (he : P.map U = R.map Z) : WeakLimit μ X R Z := by
  refine ⟨hl.meas,hm,?_⟩
  rw [show probLaw R hm = probLaw P hl.limit from ProbabilityMeasure.toMeasure_injective he.symm]
  exact hl.tendsto

theorem WeakLimit.of_further (hm : ∀ n, Measurable (X n)) (hu : Measurable U)
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ v : ℕ → ℕ,
      WeakLimit (Ω := fun n => Ω (ψ (v n))) (fun n => μ (ψ (v n))) (fun n => X (ψ (v n))) P U) :
    WeakLimit μ X P U := by
  refine ⟨hm,hu,tendsto_of_subseq_tendsto fun u ht => ?_⟩
  obtain ⟨θ,_,hθ⟩ := strictMono_subseq_of_tendsto_atTop ht
  obtain ⟨v,hl⟩ := h _ hθ
  exact ⟨θ ∘ v,hl.tendsto⟩

variable {ρ : Plane → ℝ} {H : Cutoff ρ} {s t T : ℝ}
    {Y : FieldVersions H W} {Y' : FieldVersions H V}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure R] in
theorem FieldVersions.same_path (hs : 0 < s) (ht : 0 < t) (hT : 0 ≤ T)
    (h : P.map (Y.path hs T) = R.map (Y'.path hs T)) :
    P.map (Y.path ht T) = R.map (Y'.path ht T) := by
  let A := Little H (-t)
  letI : MeasurableSpace C(Window T,A) := borel _
  letI : BorelSpace C(Window T,A) := ⟨rfl⟩
  obtain ⟨d,hd⟩ := window_embedding (E := A) hT
  let f (u : DPath T (Little H (-s))) (i : ℕ) := coeff H (-s) (u (d i))
  have hf : Measurable f := measurable_pi_lambda _ fun i =>
    (coeff_embedding H _).measurable.comp (DPath.eval_measurable (d i))
  let g (x : ℕ → A) (i : ℕ) := coeff H (-t) (x i)
  have hg : MeasurableEmbedding g :=
    (measurable_pi_lambda _ fun i => (coeff_embedding H _).measurable.comp
      (measurable_pi_apply i)).measurableEmbedding
      (fun _ _ he => funext fun i => coeff_injective H _ (congrFun he i))
  let L := windowPath (Y.field ht) (Y.continuous ht) id continuous_id (T := T) (fun _ hu => hu.1)
  let L' := windowPath (Y'.field ht) (Y'.continuous ht) id continuous_id (T := T) (fun _ hu => hu.1)
  have hm : Measurable L := hd.measurable_comp_iff.mp (measurable_pi_lambda _ fun i =>
    Y.measurable ht (d i))
  have hm' : Measurable L' := hd.measurable_comp_iff.mp (measurable_pi_lambda _ fun i =>
    Y'.measurable ht (d i))
  have he : P.map L = R.map L' := by
    apply (hg.comp hd).map_injective
    rw [Measure.map_map (hg.comp hd).measurable hm,Measure.map_map (hg.comp hd).measurable hm']
    have eq := congrArg (Measure.map f) h
    rw [Measure.map_map hf (Y.path_meas hs hT),Measure.map_map hf (Y'.path_meas hs hT)] at eq
    exact (congrArg (Measure.map · P) (funext fun w => funext fun i =>
      Y.consistent ht hs w (d i).property.1)).trans (eq.trans
        (congrArg (Measure.map · R) (funext fun w => funext fun i =>
          Y'.consistent hs ht w (d i).property.1)))
  have eq := congrArg (Measure.map DPath.ofContinuous) he
  rw [Measure.map_map DPath.continuous_ofContinuous.measurable hm,
    Measure.map_map DPath.continuous_ofContinuous.measurable hm'] at eq
  exact eq

end Kawasaki
