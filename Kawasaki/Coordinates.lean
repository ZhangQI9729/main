import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! §2, lem:fourier-borel and §7, l:gaussian-support (ii).
Separate the analytic convergence of smoothing operators from the descriptive
set theory. A field is identified by its full sequence of coefficients. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki

section Laws
variable {E I Z : Type*} [MeasurableSpace E] [StandardBorelSpace E]
  [Countable I] [MeasurableSpace Z] [StandardBorelSpace Z]
  {c : E → I → Z}

theorem coordinate_embedding (hc : ∀ i, Measurable (fun x => c x i))
    (hi : Function.Injective c) : MeasurableEmbedding c :=
  (measurable_pi_lambda _ hc).measurableEmbedding hi

theorem coordinate_sigma (hc : ∀ i, Measurable (fun x => c x i))
    (hi : Function.Injective c) :
    MeasurableSpace.comap c inferInstance = (inferInstance : MeasurableSpace E) :=
  (coordinate_embedding hc hi).comap_eq

theorem coordinate_law (hc : ∀ i, Measurable (fun x => c x i))
    (hi : Function.Injective c) {μ ν : Measure E} [IsFiniteMeasure μ]
    (heq : ∀ s : Finset I, μ.map (fun x => s.restrict (c x)) =
      ν.map (fun x => s.restrict (c x))) : μ = ν := by
  have hm := coordinate_embedding hc hi
  apply hm.map_injective
  let P (s : Finset I) := μ.map (fun x => s.restrict (c x))
  haveI (s : Finset I) : IsFiniteMeasure (P s) := by unfold P; infer_instance
  have h (ρ : Measure E) (s : Finset I) :
      (ρ.map c).map s.restrict = ρ.map (fun x => s.restrict (c x)) :=
    Measure.map_map (Finset.measurable_restrict s) hm.measurable
  exact IsProjectiveLimit.unique (P := P) (fun s => h μ s)
    (fun s => (h ν s).trans (heq s).symm)

theorem coordinate_on_subset (hc : ∀ i, Measurable (fun x => c x i))
    (hi : Function.Injective c) {s : Set E} (hs : MeasurableSet s) :
    MeasurableEmbedding (fun x : s => c x) :=
  (coordinate_embedding hc hi).comp (MeasurableEmbedding.subtype_coe hs)

end Laws

section Cutoffs
variable {E I : Type*} [MetricSpace E] [CompleteSpace E] {c : E → I → ℂ}

/-- The weak coordinate limit and the strong limit agree whenever both exist. -/
theorem cutoff_membership (hc : ∀ i, Continuous (fun x => c x i))
    {S : ℕ → E} {u : I → ℂ}
    (hweak : ∀ i, Tendsto (fun j => c (S j) i) atTop (𝓝 (u i)))
    (hs : ∀ v, c v = u → Tendsto S atTop (𝓝 v)) :
    u ∈ range c ↔ CauchySeq S := by
  constructor
  · rintro ⟨v, hv⟩
    exact (hs v hv).cauchySeq
  intro h
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete h
  exact ⟨v, funext fun i => tendsto_nhds_unique (((hc i).tendsto v).comp hv) (hweak i)⟩

theorem measurable_cutoff_membership [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] [Countable I] (hc : ∀ i, Continuous (fun x => c x i))
    {S : ℕ → (I → ℂ) → E} (hm : ∀ j, Measurable (S j))
    (hweak : ∀ u i, Tendsto (fun j => c (S j u) i) atTop (𝓝 (u i)))
    (hs : ∀ v, Tendsto (fun j => S j (c v)) atTop (𝓝 v)) :
    MeasurableSet (range c) := by
  have he : range c = {u | ∃ v, Tendsto (fun j => S j u) atTop (𝓝 v)} := by
    ext u
    rw [cutoff_membership hc (hweak u) (by rintro v rfl; exact hs v)]
    exact ⟨cauchySeq_tendsto_of_complete, fun ⟨_, hv⟩ => hv.cauchySeq⟩
  rw [he]
  exact measurableSet_exists_tendsto hm

end Cutoffs

section Paths
variable {E I T D : Type*} [MetricSpace E] [MetricSpace T]
  {d : D → T} {c : E → I → ℂ}

def sampledCoords (d : D → T) (c : E → I → ℂ) (u : C(T,E)) (p : D × I) := c (u (d p.1)) p.2

theorem sampled_inj (hd : DenseRange d) (hi : Function.Injective c) :
    Function.Injective (sampledCoords d c) := by
  intro u v huv
  apply DFunLike.coe_injective
  apply hd.equalizer u.continuous v.continuous
  exact funext fun j => hi (funext fun i => congrFun huv (j, i))

theorem sampled_cont (d : D → T) (hc : ∀ i, Continuous (fun x => c x i)) (p : D × I) :
    Continuous (fun u : C(T,E) => sampledCoords d c u p) :=
  (hc p.2).comp (continuous_eval_const (d p.1))

variable [CompactSpace T]

theorem sampled_borel [MeasurableSpace C(T,E)] [BorelSpace C(T,E)]
    [CompleteSpace E] [SecondCountableTopology E] [Countable I] [Countable D]
    (hd : DenseRange d) (hc : ∀ i, Continuous (fun x => c x i))
    (hi : Function.Injective c) :
    MeasurableSpace.comap (sampledCoords d c) inferInstance = borel C(T,E) := by
  rw [← BorelSpace.measurable_eq]
  exact coordinate_sigma (fun p => (sampled_cont d hc p).measurable) (sampled_inj hd hi)

theorem sampled_cauchy (hd : DenseRange d) {S : ℕ → C(T,E)} :
    CauchySeq S ↔ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ∀ j, dist (S m (d j)) (S n (d j)) ≤ ε := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun m hm n hn => fun j =>
      (ContinuousMap.dist_le hε.le).mp (hN m hm n hn).le (d j)⟩
  intro h ε hε
  obtain ⟨N, hN⟩ := h _ (half_pos hε)
  refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply (ContinuousMap.dist_le (half_pos hε).le).mpr
  exact fun t => hd.induction_on (p := fun s => dist (S m s) (S n s) ≤ ε / 2) t
    (isClosed_le ((S m).continuous.dist (S n).continuous) continuous_const) (hN m hm n hn)

omit [CompactSpace T] in
theorem continuous_path_membership [CompleteSpace E] (hd : DenseRange d)
    (hc : ∀ i, Continuous (fun x => c x i))
    {U : T → I → ℂ} (hU : ∀ i, Continuous (fun t => U t i))
    {S : ℕ → C(T,E)}
    (hw : ∀ j i, Tendsto (fun n => c (S n (d j)) i) atTop (𝓝 (U (d j) i)))
    (hs : ∀ v : C(T,E), (∀ t, c (v t) = U t) → Tendsto S atTop (𝓝 v)) :
    (∃ v : C(T,E), ∀ t, c (v t) = U t) ↔ CauchySeq S := by
  constructor
  · rintro ⟨v, hv⟩
    exact (hs v hv).cauchySeq
  intro h
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete h
  refine ⟨v, fun t => funext fun i => ?_⟩
  have he := hd.equalizer ((hc i).comp v.continuous) (hU i)
    (funext fun j => tendsto_nhds_unique (((sampled_cont d hc (j,i)).tendsto v).comp hv)
      (hw j i))
  exact congrFun he t

end Paths
end Kawasaki

