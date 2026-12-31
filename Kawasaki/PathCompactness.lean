import Kawasaki.AsymptoticAscoli

/-! Compact closure of an array of path sets. Bounded indices are
handled inside their own compact sets. For divergent indices the
asymptotic modulus forces a continuous uniform limit. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {E : Type} [MetricSpace E]

theorem compact_closure_of_subseq {A : Set E}
    (he : ∀ f : ℕ → E, (∀ n, f n ∈ A) →
      ∃ x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 x)) :
    IsCompact (closure A) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro f hf
  choose g hg hd using fun n => Metric.mem_closure_iff.mp (hf n)
    (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨x,φ,hφ,hx⟩ := he g hg
  have ht : Tendsto (f ∘ φ) atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hr := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    filter_upwards [hr.eventually (gt_mem_nhds (half_pos hε)),
      Metric.tendsto_nhds.mp hx _ (half_pos hε)] with n h1 h2
    exact (dist_triangle _ (g (φ n)) _).trans_lt
      ((add_lt_add ((hd (φ n)).trans h1) h2).trans_eq (add_halves ε))
  exact ⟨x,isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun n => hf _),φ,hφ,ht⟩

namespace DPath
variable [CompleteSpace E] {T : ℝ} {d : ℕ → Window T}
    {K : ℕ → Set E} {A C : ℕ → Set (DPath T E)} {r : ℕ → ℝ}

def SmallOsc (f : DPath T E) (h r : ℝ) :=
  ∀ x y, dist x y ≤ h → dist (f x) (f y) ≤ r

theorem compact_closure (hd : DenseRange d) (hk : ∀ i, IsCompact (K i))
    (hc : ∀ n, IsCompact (C n)) (ha : ∀ n, A n ⊆ C n)
    (hv : ∀ n, ∀ f ∈ A n, ∀ i, f (d i) ∈ K i)
    (hm : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ f ∈ A n, SmallOsc f δ ε) :
    IsCompact (closure (⋃ n, A n)) := by
  apply compact_closure_of_subseq
  intro f hf
  choose n hn using fun i => mem_iUnion.mp (hf i)
  by_cases ht : Tendsto n atTop atTop
  · have he : AsymptoticModulus (fun i => (f i).val) := by
      intro ε hε
      obtain ⟨δ,hδ,h⟩ := hm ε hε
      exact ⟨δ,hδ,(ht.eventually h).mono fun i hi => hi _ (hn i)⟩
    obtain ⟨g,φ,hφ,hg⟩ := he.ascoli hd hk (fun i => hv _ _ (hn i))
    exact ⟨ofContinuous g,φ,hφ,(tendsto_iff_uniform (f := ofContinuous g) g.continuous).mpr hg⟩
  rw [tendsto_atTop] at ht
  obtain ⟨N,hN⟩ := not_forall.mp ht
  have hu : ∃ᶠ i in atTop, f i ∈ ⋃ j ∈ Set.Iic N, C j := by
    apply (show ∃ᶠ i in atTop, ¬ N ≤ n i from not_eventually.mp hN).mono
    intro i hi
    exact mem_iUnion₂.mpr ⟨n i,(lt_of_not_ge hi).le,ha _ (hn i)⟩
  obtain ⟨g,_,φ,hφ,hg⟩ := ((finite_Iic N).isCompact_biUnion fun j _ =>
    hc j).isSeqCompact.subseq_of_frequently_in hu
  exact ⟨g,φ,hφ,hg⟩

end DPath
end Kawasaki
