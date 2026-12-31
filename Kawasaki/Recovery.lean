import Kawasaki.Truncation

/-! §8, c:real. Recovery along the full sequence of lattice sizes and pullback
along the field map, with exact equality of relative entropies. -/
open MeasureTheory InformationTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Kawasaki

private theorem diagonal_approx {A B : Type*} [Nonempty A] [TopologicalSpace B]
    [TopologicalSpace.MetrizableSpace B] (F : ℕ → A → B) (G : A → B)
    (hg : ∀ a, Tendsto (fun n => F n a) atTop (𝓝 (G a)))
    (b : B) (hb : b ∈ closure (range G)) :
    ∃ u : ℕ → A, Tendsto (fun n => F n (u n)) atTop (𝓝 b) := by
  letI := TopologicalSpace.metrizableSpaceMetric B
  let d (n : ℕ) (a : A) := dist b (F n a)
  have sel (n : ℕ) : ∃ a, d n a < (⨅ z, d n z) + 1 / (n + 1 : ℝ) :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose u hu using sel
  refine ⟨u, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨_, ⟨a,rfl⟩, ha⟩ := Metric.mem_closure_iff.mp hb (ε/2) (half_pos hε)
  have hd := (tendsto_const_nhds (x := b)).dist (hg a)
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [hd.eventually (gt_mem_nhds ha), ht.eventually (gt_mem_nhds (half_pos hε))]
    with n hn hn'
  have hbd : BddBelow (range (d n)) := ⟨0, by rintro _ ⟨x,rfl⟩; exact dist_nonneg⟩
  rw [dist_comm]
  exact (hu n).trans ((add_lt_add ((ciInf_le hbd a).trans_lt hn) hn').trans_eq
    (add_halves ε))

theorem recovery_laws {E : Type*} [MetricSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] {Q : ℕ → ProbabilityMeasure E}
    {q : ProbabilityMeasure E} (hq : Tendsto Q atTop (𝓝 q))
    (p : ProbabilityMeasure E) (h : klDiv (p : Measure E) q ≠ ∞) :
    ∃ ρ : ℕ → ProbabilityMeasure E, Tendsto ρ atTop (𝓝 p) ∧
      (∀ n, klDiv (ρ n : Measure E) (Q n) ≠ ∞) ∧
      Tendsto (fun n => klDiv (ρ n : Measure E) (Q n)) atTop (𝓝 (klDiv (p : Measure E) q)) := by
  obtain ⟨u,hu⟩ := diagonal_approx
    (fun n (v : E →ᵇ ℝ) => tiltPair (Q n) v (continuous_test v))
    (fun v : E →ᵇ ℝ => tiltPair q v (continuous_test v)) (tilt_fixed_test hq)
    _ (finite_entropy_mem_closure p q h)
  refine ⟨fun n => tiltLaw (Q n) (u n) (continuous_test _), hu.fst_nhds, ?_, hu.snd_nhds⟩
  intro n
  rw [tilt_entropy]
  exact ENNReal.ofReal_ne_top

theorem lift_law {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (μ : ProbabilityMeasure S) (X : S → E) (hx : Measurable X) (ρ : ProbabilityMeasure E)
    (ha : (ρ : Measure E) ≪ (μ : Measure S).map X) :
    ∃ p : ProbabilityMeasure S, p.map hx.aemeasurable = ρ ∧
      (p : Measure S) = (μ : Measure S).withDensity
        ((ρ : Measure E).rnDeriv ((μ : Measure S).map X) ∘ X) ∧
      klDiv (p : Measure S) μ = klDiv (ρ : Measure E) ((μ : Measure S).map X) := by
  let base := (μ : Measure S).map X
  haveI : IsProbabilityMeasure base := Measure.isProbabilityMeasure_map hx.aemeasurable
  let d := (ρ : Measure E).rnDeriv base
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  let ν := (μ : Measure S).withDensity (d ∘ X)
  have hmap : ν.map X = (ρ : Measure E) := by
    calc
      _ = base.withDensity d := by
        ext s hs
        rw [Measure.map_apply hx hs, withDensity_apply _ (hx hs), withDensity_apply _ hs,
          setLIntegral_map hs hd hx]
        rfl
      _ = _ := Measure.withDensity_rnDeriv_eq _ _ ha
  have hprob : IsProbabilityMeasure ν := by
    have hu := congrArg (fun m : Measure E => m univ) hmap
    simpa [isProbabilityMeasure_iff, Measure.map_apply hx] using hu
  refine ⟨⟨ν,hprob⟩, ProbabilityMeasure.toMeasure_injective hmap, rfl, ?_⟩
  change klDiv ν (μ : Measure S) = klDiv (ρ : Measure E) base
  have hac : ν ≪ μ := withDensity_absolutelyContinuous _ _
  rw [klDiv_eq_lintegral_klFun, klDiv_eq_lintegral_klFun, if_pos hac, if_pos ha]
  have hm : Measurable (fun x => ENNReal.ofReal (klFun (d x).toReal)) := by fun_prop
  rw [lintegral_map (f := fun x => ENNReal.ofReal (klFun (d x).toReal)) hm hx]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_withDensity (μ : Measure S) (hd.comp hx)] with w hw
  change ν.rnDeriv μ w = d (X w) at hw
  rw [hw]

theorem realization {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
    {E : Type*} [MetricSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : ∀ n, ProbabilityMeasure (S n)) (X : ∀ n, S n → E) (hx : ∀ n, Measurable (X n))
    {q : ProbabilityMeasure E}
    (hq : Tendsto (fun n => (μ n).map (hx n).aemeasurable) atTop (𝓝 q))
    (p : ProbabilityMeasure E) (h : klDiv (p : Measure E) q ≠ ∞) :
    ∃ init : ∀ n, ProbabilityMeasure (S n),
      Tendsto (fun n => (init n).map (hx n).aemeasurable) atTop (𝓝 p) ∧
      (∀ n, klDiv (init n : Measure (S n)) (μ n) ≠ ∞) ∧
      (∃ C : ℝ, ∀ n, (klDiv (init n : Measure (S n)) (μ n)).toReal ≤ C) ∧
      Tendsto (fun n => klDiv (init n : Measure (S n)) (μ n)) atTop
        (𝓝 (klDiv (p : Measure E) q)) := by
  obtain ⟨ρ,hρ,hfin,he⟩ := recovery_laws hq p h
  choose init hmap _ hcost using fun n =>
    lift_law (μ n) (X n) (hx n) (ρ n) (klDiv_ne_top_iff.mp (hfin n)).1
  have ht : Tendsto (fun n => klDiv (init n : Measure (S n)) (μ n)) atTop
      (𝓝 (klDiv (p : Measure E) q)) :=
    he.congr (fun n => (hcost n).symm)
  obtain ⟨C,hC⟩ := ((ENNReal.tendsto_toReal h).comp ht).bddAbove_range
  exact ⟨init, hρ.congr (fun n => (hmap n).symm),
    fun n => (hcost n).trans_ne (hfin n), ⟨C,fun n => hC ⟨n,rfl⟩⟩, ht⟩

end Kawasaki
