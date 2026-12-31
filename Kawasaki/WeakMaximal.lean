import Kawasaki.Peak

/-! First crossing on a finite observation set, and passage to
a countable watch set. Domination need only hold almost surely
at each deterministic comparison time. -/
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝓕 : Filtration ℝ m} {M L : ℝ → Ω → ℝ} {a b x c : ℝ}
    (hm : StronglyAdapted 𝓕 M) (hl : Martingale L 𝓕 μ)
    (hdom : ∀ t ∈ Set.Icc a b, ∀ᵐ w ∂μ, x < |M t w| → c ≤ L t w)
include hm hl hdom

theorem first_crossing {D : Finset ℝ} (hx : 0 ≤ x) (hd : ∀ r ∈ D, r ∈ Set.Icc a b) :
    μ.real {w | x < maxMesh M D w} * c ≤ ∫ w in {w | x < maxMesh M D w}, L b w ∂μ := by
  induction D using Finset.induction_on_max with
  | h0 => simp [not_lt.mpr hx]
  | step t D ht ih =>
    let E := {w | x < maxMesh M D w}
    let B := {w | x < maxMesh M (insert t D) w}
    have hsub : E ⊆ B := fun w hw => lt_of_lt_of_le hw (maxMesh_mono (subset_insert _ _) w)
    have hme (S : Finset ℝ) (hS : ∀ r ∈ S, r ≤ t) :
        MeasurableSet[𝓕 t] {w | x < maxMesh M S w} :=
      measurableSet_lt measurable_const
        (maxMesh_measurable fun r hr => (hm.stronglyMeasurable_le (hS r hr)).measurable)
    have hA : MeasurableSet[𝓕 t] (B \ E) :=
      (hme _ fun r hr => (mem_insert.mp hr).elim Eq.le fun h => (ht r h).le).diff
        (hme _ fun r hr => (ht r hr).le)
    have hA' := 𝓕.le _ _ hA
    have htt := hd t (mem_insert_self _ _)
    have hle : ∀ᵐ w ∂μ.restrict (B \ E), c ≤ L t w := by
      filter_upwards [ae_restrict_mem hA',ae_restrict_of_ae (hdom t htt)] with w hw he
      have h1 : x < maxMesh M (insert t D) w := hw.1
      rw [maxMesh_insert,lt_max_iff] at h1
      exact he (h1.resolve_right hw.2)
    have hu := integral_mono_ae (integrable_const _) (hl.integrable t).integrableOn hle
    rw [setIntegral_const,smul_eq_mul,hl.setIntegral_eq htt.2 hA] at hu
    change μ.real B * c ≤ ∫ w in B, L b w ∂μ
    rw [← Set.union_diff_cancel hsub,measureReal_union Set.disjoint_sdiff_right hA',add_mul,
      setIntegral_union Set.disjoint_sdiff_right hA' (hl.integrable b).integrableOn
        (hl.integrable b).integrableOn]
    exact add_le_add (ih (fun r hr => hd r (mem_insert_of_mem hr))) hu

theorem weak_maximal (hr : RegularOn M a b) (hab : a ≤ b)
    (hx : 0 ≤ x) (hc : 0 ≤ c) (hn : ∀ᵐ w ∂μ, 0 ≤ L b w) :
    μ.real {w | x < peak M a b w} * c ≤ ∫ w, L b w ∂μ := by
  obtain ⟨g,hg⟩ := (watch_countable a b).exists_eq_range (Set.insert_nonempty _ _)
  let D (n : ℕ) := (range n).image g
  let E (n : ℕ) := {w | x < maxMesh M (D n) w}
  have he : Monotone E := fun _ _ hij w hw =>
    lt_of_lt_of_le hw (maxMesh_mono (image_mono g (range_mono hij)) w)
  have hsub : {w | x < peak M a b w} ⊆ ⋃ n, E n := by
    intro w hw
    obtain ⟨n,hn⟩ := ((hr.approx hab hg w).eventually (lt_mem_nhds hw)).exists
    exact Set.mem_iUnion.mpr ⟨n,lt_of_lt_of_le hn (min_le_right _ _)⟩
  apply (mul_le_mul_of_nonneg_right (measureReal_mono hsub) hc).trans
  have ht : Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real (⋃ n, E n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop he)
  apply le_of_tendsto' (ht.mul_const c)
  intro n
  have hd (r : ℝ) (hr : r ∈ D n) : r ∈ Set.Icc a b := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact watch_sub hab (hg.symm ▸ Set.mem_range_self i)
  exact (first_crossing hm hl hdom hx hd).trans (setIntegral_le_integral (hl.integrable b) hn)

end Kawasaki

