import Kawasaki.DoobMesh

/-! Right-continuous bounded paths. The maximum here is the actual
supremum over the real time interval, including the terminal time. -/
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    {M : ℝ → Ω → ℝ} {a T t : ℝ}

def peak (M : ℝ → Ω → ℝ) (a T : ℝ) (w : Ω) : ℝ :=
  ⨆ r : Set.Icc a T, |M r w|

def watch (a T : ℝ) : Set ℝ := insert T (Set.Icc a T ∩ Set.range ((↑) : ℚ → ℝ))

theorem watch_countable (a T : ℝ) : (watch a T).Countable :=
  ((Set.countable_range _).mono (Set.inter_subset_right (s := Set.Icc a T))).insert T

theorem watch_sub (ha : a ≤ T) : watch a T ⊆ Set.Icc a T :=
  Set.insert_subset ⟨ha,le_rfl⟩ Set.inter_subset_left

structure RegularOn (M : ℝ → Ω → ℝ) (a T : ℝ) : Prop where
  right : ∀ w, ∀ r ∈ Set.Ico a T, ContinuousWithinAt (fun u => M u w) (Set.Ici r) r
  bdd : ∀ w, ∃ C : ℝ, ∀ r ∈ Set.Icc a T, |M r w| ≤ C

theorem peak_le (ha : a ≤ T) {w : Ω} {C : ℝ}
    (h : ∀ r ∈ Set.Icc a T, |M r w| ≤ C) : peak M a T w ≤ C := by
  haveI : Nonempty (Set.Icc a T) := ⟨⟨a,le_rfl,ha⟩⟩
  exact ciSup_le fun r => h r r.property

namespace RegularOn
variable (h : RegularOn M a T)
include h

theorem le_peak (ht : t ∈ Set.Icc a T) (w : Ω) : |M t w| ≤ peak M a T w := by
  obtain ⟨C,hC⟩ := h.bdd w
  exact le_ciSup (f := fun r : Set.Icc a T => |M r w|)
    ⟨C,Set.forall_mem_range.mpr fun r => hC _ r.property⟩ (⟨t,ht⟩ : Set.Icc a T)

theorem nonneg (ha : a ≤ T) (w : Ω) : 0 ≤ peak M a T w :=
  (abs_nonneg _).trans (h.le_peak (Set.left_mem_Icc.mpr ha) w)

theorem from_watch (ha : a ≤ T) {w : Ω} {C : ℝ}
    (hb : ∀ r ∈ watch a T, |M r w| ≤ C) : peak M a T w ≤ C := by
  apply peak_le ha
  intro t ht
  rcases ht.2.eq_or_lt with rfl|ht'
  · exact hb _ (Set.mem_insert _ _)
  by_contra! hlt
  have he := (h.right w t ⟨ht.1,ht'⟩).abs.eventually (lt_mem_nhds hlt)
  obtain ⟨u,hu,hv⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp he
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min ht' hu)
  exact (hb q (Set.mem_insert_of_mem _ ⟨⟨ht.1.trans hq.le,(lt_min_iff.mp hq').1.le⟩,q,rfl⟩)).not_gt
    (hv (show (q:ℝ) ∈ Set.Ico t u from ⟨hq.le,(lt_min_iff.mp hq').2⟩))

theorem ae_peak_le (ha : a ≤ T) {C : Ω → ℝ}
    (hb : ∀ r ∈ Set.Icc a T, ∀ᵐ w ∂μ, |M r w| ≤ C w) :
    ∀ᵐ w ∂μ, peak M a T w ≤ C w := by
  filter_upwards [(ae_ball_iff (watch_countable a T)).mpr (fun r hr => hb r (watch_sub ha hr))]
    with w hw
  exact h.from_watch ha hw

theorem approx (ha : a ≤ T) {g : ℕ → ℝ} (hg : watch a T = Set.range g) (w : Ω) :
    Tendsto (fun n : ℕ => capped M ((range n).image g) n w) atTop (𝓝 (peak M a T w)) := by
  have ht (i : ℕ) : g i ∈ Set.Icc a T :=
    watch_sub ha (hg.symm ▸ Set.mem_range_self i)
  let f (n : ℕ) := capped M ((range n).image g) n w
  have hm : Monotone f := fun _ _ hle => min_le_min (Nat.cast_le.mpr hle)
    (maxMesh_mono (image_mono g (range_mono hle)) w)
  have hu (n : ℕ) : f n ≤ peak M a T w := by
    apply (min_le_right _ _).trans
    apply maxMesh_le (h.nonneg ha w)
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact h.le_peak (ht i) w
  have hb : BddAbove (Set.range f) := ⟨_,Set.forall_mem_range.mpr hu⟩
  have eq : (⨆ n, f n) = peak M a T w := by
    refine le_antisymm (ciSup_le hu) (h.from_watch ha ?_)
    rw [hg]
    rintro _ ⟨i,rfl⟩
    obtain ⟨n,hn⟩ := exists_nat_gt |M (g i) w|
    apply le_trans _ (le_ciSup hb (max (i+1) n))
    exact le_min (hn.le.trans (Nat.cast_le.mpr (le_max_right _ _)))
      (le_maxMesh (mem_image_of_mem g (mem_range.mpr (lt_of_lt_of_le
        (Nat.lt_succ_self _) (le_max_left _ _)))) w)
  rw [← eq]
  exact tendsto_atTop_ciSup hm hb

theorem measurable (ha : a ≤ T) (hm : ∀ r ∈ Set.Icc a T, Measurable (M r)) :
    Measurable (peak M a T) := by
  obtain ⟨g,hg⟩ := (watch_countable a T).exists_eq_range (Set.insert_nonempty _ _)
  apply measurable_of_tendsto_metrizable (f := fun n : ℕ => capped M ((range n).image g) n)
  · intro n
    apply measurable_const.min
    apply maxMesh_measurable
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact hm _ (watch_sub ha (hg.symm ▸ Set.mem_range_self i))
  · exact tendsto_pi_nhds.mpr (h.approx ha hg)

end RegularOn
end Kawasaki
