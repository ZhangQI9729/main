import Kawasaki.EntropyEquality
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! §8, c:real. For an entropy recovery sequence the path limit is forced
by equality in data processing. This argument works simultaneously for any
observation space on which equilibrium convergence has already been proved. -/
open MeasureTheory InformationTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Kawasaki

section CountableStart
variable {S E : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [MeasurableSpace E]

def mixture (μ : ProbabilityMeasure S) (K : S → Measure E) [∀ x, IsProbabilityMeasure (K x)] :
    ProbabilityMeasure E :=
  ⟨(μ : Measure S).bind K,
    isProbabilityMeasure_bind (measurable_of_countable K).aemeasurable
      (ae_of_all _ fun _ => inferInstance)⟩

theorem entropy_mixture (p q : ProbabilityMeasure S) (K : S → Measure E)
    [∀ x, IsProbabilityMeasure (K x)] :
    klDiv (mixture p K : Measure E) (mixture q K) ≤ klDiv (p : Measure S) q := by
  by_cases h : (p : Measure S) ≪ (q : Measure S)
  swap
  · rw [klDiv_of_not_ac h]; exact le_top
  let L (x : S) := (K x).map (Prod.mk x)
  haveI hp (x : S) : IsProbabilityMeasure (L x) :=
    Measure.isProbabilityMeasure_map measurable_prodMk_left.aemeasurable
  have h0 (x : S) : ∀ᵐ z ∂L x, z.1 = x := by
    apply (ae_map_iff measurable_prodMk_left.aemeasurable
      (measurableSet_eq_fun measurable_fst measurable_const)).mpr
    exact ae_of_all _ fun _ => rfl
  have hm (m : ProbabilityMeasure S) :
      (mixture m L : Measure (S × E)).map Prod.snd = (mixture m K : Measure E) := by
    ext s hs
    simp only [mixture, ProbabilityMeasure.coe_mk]
    rw [Measure.map_apply measurable_snd hs,
      Measure.bind_apply (measurable_snd hs) (measurable_of_countable L).aemeasurable,
      Measure.bind_apply hs (measurable_of_countable K).aemeasurable]
    exact lintegral_congr fun _ => Measure.map_apply measurable_prodMk_left (measurable_snd hs)
  rw [← hm p, ← hm q]
  refine (entropy_map_le measurable_snd).trans ?_
  exact (path_entropy h (measurable_of_countable L) measurable_fst h0).2.le

theorem mixture_initial {F : Type*} [MeasurableSpace F] (μ : ProbabilityMeasure S)
    (K : S → Measure E) [∀ x, IsProbabilityMeasure (K x)]
    {Y : E → F} (hy : Measurable Y) (X : S → F) (h0 : ∀ x, ∀ᵐ w ∂K x, Y w = X x) :
    (mixture μ K).map hy.aemeasurable = μ.map (measurable_of_countable X).aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  ext s hs
  rw [Measure.map_apply hy hs, Measure.map_apply (measurable_of_countable X) hs]
  unfold mixture
  rw [ProbabilityMeasure.coe_mk, Measure.bind_apply (hy hs) (measurable_of_countable K).aemeasurable,
    ← lintegral_indicator_one ((measurable_of_countable X) hs)]
  apply lintegral_congr
  intro x
  have eq : Y ⁻¹' s =ᵐ[K x] (fun _ => X x) ⁻¹' s := by
    filter_upwards [h0 x] with w hw
    change (Y w ∈ s) = (X x ∈ s)
    rw [hw]
  rw [measure_congr eq]
  by_cases hx : X x ∈ s <;> simp [hx]

end CountableStart

section Limits
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

theorem tight_of_weak {Q : ℕ → ProbabilityMeasure E} {q : ProbabilityMeasure E}
    (hq : Tendsto Q atTop (𝓝 q)) : IsTightMeasureSet (range fun n => (Q n : Measure E)) := by
  have hc : IsCompact (closure (range Q)) :=
    hq.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) hq.isCompact_insert_range.isClosed)
  simpa only [mem_range, exists_exists_eq_and] using isTightMeasureSet_of_isCompact_closure hc

omit [CompleteSpace E] in
theorem weak_of_tight_unique {P : ℕ → ProbabilityMeasure E} {p : ProbabilityMeasure E}
    (ht : IsTightMeasureSet (range fun n => (P n : Measure E)))
    (hid : ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∀ r : ProbabilityMeasure E,
       Tendsto (P ∘ u) atTop (𝓝 r) → r = p) :
    Tendsto P atTop (𝓝 p) := by
  have hc : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    simpa only [mem_range, exists_exists_eq_and] using ht
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨r, _, v, hv,hr⟩ := hc.tendsto_subseq
    (x := P ∘ u) (fun n => subset_closure ⟨u n,rfl⟩)
  rw [hid (u ∘ v) (hu.comp hv.tendsto_atTop) r hr] at hr
  exact ⟨v,hr⟩

/-- The observation Y will be evaluation of a path at time zero. -/
theorem recovery_path_limit {F : Type*} [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] (Y : E → F) (hy : Continuous Y)
    {P Q : ℕ → ProbabilityMeasure E} {q : ProbabilityMeasure E} {p : ProbabilityMeasure F}
    (hq : Tendsto Q atTop (𝓝 q))
    (hp : Tendsto (fun n => (P n).map hy.measurable.aemeasurable) atTop (𝓝 p))
    (hfin : klDiv (p : Measure F) ((q : Measure E).map Y) ≠ ∞)
    {a : ℕ → ℝ≥0∞} (ha : ∀ n, a n ≠ ∞)
    (hc : ∀ n, klDiv (P n : Measure E) (Q n) ≤ a n)
    (hl : Tendsto a atTop (𝓝 (klDiv (p : Measure F) ((q : Measure E).map Y)))) :
    ∃ r : ProbabilityMeasure E, Tendsto P atTop (𝓝 r) ∧
      (r : Measure E) = (q : Measure E).withDensity
        (((p : Measure F).rnDeriv ((q : Measure E).map Y)) ∘ Y) := by
  have ac := (klDiv_ne_top_iff.mp hfin).1
  obtain ⟨r, _, hr, _⟩ := lift_law q Y hy.measurable p ac
  refine ⟨r, ?_, hr⟩
  have hbd : ∃ C : ℝ, ∀ n, (klDiv (P n : Measure E) (Q n)).toReal ≤ C := by
    obtain ⟨C,hC⟩ := ((ENNReal.tendsto_toReal hfin).comp hl).bddAbove_range
    exact ⟨C, fun n => (ENNReal.toReal_mono (ha n) (hc n)).trans (hC ⟨n,rfl⟩)⟩
  obtain ⟨C,hC⟩ := hbd
  have ht := tight_transfer (Ω := fun _ => E) (fun n => (P n : Measure E))
    (fun n => (Q n : Measure E)) (fun _ => id) (fun _ => measurable_id)
    (fun n => ne_top_of_le_ne_top (ha n) (hc n)) hC (by simpa using tight_of_weak hq)
  simp only [Measure.map_id] at ht
  apply weak_of_tight_unique ht
  intro u hu R hR
  have hm : (R : Measure E).map Y = (p : Measure F) := by
    have hx := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hR hy
    have hh : R.map hy.measurable.aemeasurable = p := tendsto_nhds_unique hx (hp.comp hu)
    exact congrArg ProbabilityMeasure.toMeasure hh
  have hle : klDiv (R : Measure E) q ≤ klDiv (p : Measure F) ((q : Measure E).map Y) := by
    refine (weak_entropy_liminf hR (hq.comp hu)).trans ?_
    rw [← (hl.comp hu).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => hc (u n))
  have hi := entropy_equality_tilt R q hy.measurable (ne_top_of_le_ne_top hfin hle)
    (by rwa [hm])
  rw [hm] at hi
  exact ProbabilityMeasure.toMeasure_injective (hi.trans hr.symm)

end Limits

/-- c:real conditional only on the two equilibrium convergence statements.
The same sequence of initial measures works for every admissible path space and
kernel. The universal quantifier over path spaces is after the choice of init. -/
theorem realization_with_paths {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
    [∀ n, Countable (S n)] [∀ n, MeasurableSingletonClass (S n)]
    {F : Type*} [MetricSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : ∀ n, ProbabilityMeasure (S n)) (X : ∀ n, S n → F) {q : ProbabilityMeasure F}
    (hq : Tendsto (fun n => (μ n).map (measurable_of_countable (X n)).aemeasurable)
      atTop (𝓝 q)) (p : ProbabilityMeasure F) (h : klDiv (p : Measure F) q ≠ ∞) :
    ∃ init : ∀ n, ProbabilityMeasure (S n),
      Tendsto (fun n => (init n).map (measurable_of_countable (X n)).aemeasurable)
        atTop (𝓝 p) ∧
      (∀ n, klDiv (init n : Measure (S n)) (μ n) ≠ ∞) ∧
      (∃ C : ℝ, ∀ n, (klDiv (init n : Measure (S n)) (μ n)).toReal ≤ C) ∧
      Tendsto (fun n => klDiv (init n : Measure (S n)) (μ n)) atTop
        (𝓝 (klDiv (p : Measure F) q)) ∧
      ∀ {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
        [SecondCountableTopology E] [CompleteSpace E]
        (Y : E → F) (_ : Continuous Y) (K : ∀ n, S n → Measure E)
        [∀ n x, IsProbabilityMeasure (K n x)], (∀ n x, ∀ᵐ w ∂K n x, Y w = X n x) →
        ∀ Q : ProbabilityMeasure E, Tendsto (fun n => mixture (μ n) (K n)) atTop (𝓝 Q) →
        ∃ P : ProbabilityMeasure E, Tendsto (fun n => mixture (init n) (K n)) atTop (𝓝 P) ∧
          (P : Measure E) = (Q : Measure E).withDensity (((p : Measure F).rnDeriv q) ∘ Y) := by
  obtain ⟨init,hinit,hfin,hbound,hcost⟩ :=
    realization μ X (fun n => measurable_of_countable _) hq p h
  refine ⟨init, hinit, hfin, hbound, hcost, ?_⟩
  intro E _ _ _ _ _ Y hy K _ h0 Q hQ
  have hpush : (Q : Measure E).map Y = (q : Measure F) := by
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ hy
    have hh : Q.map hy.measurable.aemeasurable = q :=
      tendsto_nhds_unique hm (hq.congr fun n =>
        (mixture_initial (μ n) (K n) hy.measurable (X n) (h0 n)).symm)
    exact congrArg ProbabilityMeasure.toMeasure hh
  have ht : Tendsto (fun n => (mixture (init n) (K n)).map hy.measurable.aemeasurable)
      atTop (𝓝 p) :=
    hinit.congr fun n => (mixture_initial (init n) (K n) hy.measurable (X n) (h0 n)).symm
  have result := recovery_path_limit Y hy hQ ht (by rwa [hpush]) hfin
    (fun n => entropy_mixture (init n) (μ n) (K n)) (by rwa [hpush])
  rwa [hpush] at result

end Kawasaki
