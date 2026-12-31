import Kawasaki.CompactLaw

/-! Sequential Ascoli criterion with an asymptotic modulus. The
approximating maps themselves need not be continuous. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {A E : Type} [MetricSpace A] [MetricSpace E]

def AsymptoticModulus (F : ℕ → A → E) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
    ∀ x y, dist x y ≤ δ → dist (F n x) (F n y) ≤ ε

variable {F : ℕ → A → E} {d : ℕ → A}

theorem AsymptoticModulus.subseq (h : AsymptoticModulus F) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    AsymptoticModulus (F ∘ φ) := by
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := h ε hε
  exact ⟨δ,hδ,hφ.tendsto_atTop.eventually he⟩

theorem AsymptoticModulus.uniform [CompactSpace A] (h : AsymptoticModulus F)
    (hd : DenseRange d) {g : ℕ → E}
    (he : ∀ i, Tendsto (fun n => F n (d i)) atTop (𝓝 (g i))) :
    UniformCauchySeqOn F atTop univ := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  have hr : 0 < ε/5 := by linarith
  obtain ⟨δ,hδ,hv⟩ := h _ hr
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun i => Metric.ball (d i) δ)
    (fun _ => Metric.isOpen_ball) (fun x _ => mem_iUnion.mpr (hd.exists_dist_lt x hδ))
  have hu : ∀ᶠ n in atTop, ∀ i ∈ s, dist (F n (d i)) (g i) < ε/5 :=
    (eventually_all_finset _).mpr fun i _ => Metric.tendsto_nhds.mp (he i) _ hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.and hu)
  refine ⟨N,fun m hm n hn x _ => ?_⟩
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  have ht := (Metric.mem_ball.mp hx).le
  have h1 := (dist_triangle (F m x) (F m (d i)) (g i)).trans
    (add_le_add ((hN _ hm).1 _ _ ht) ((hN _ hm).2 i hi).le)
  have h2 := (dist_triangle (F n x) (F n (d i)) (g i)).trans
    (add_le_add ((hN _ hn).1 _ _ ht) ((hN _ hn).2 i hi).le)
  rw [dist_comm (F n x)] at h2
  exact (dist_triangle _ (g i) _).trans_lt ((add_le_add h1 h2).trans_lt (by linarith))

theorem AsymptoticModulus.continuous (h : AsymptoticModulus F)
    {f : A → E} (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) : Continuous f := by
  apply UniformContinuous.continuous
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := h _ (half_pos hε)
  refine ⟨δ,hδ,fun x y hxy => ?_⟩
  exact (le_of_tendsto ((ht x).dist (ht y)) (he.mono fun _ hh => hh x y hxy.le)).trans_lt
    (half_lt_self hε)

theorem AsymptoticModulus.ascoli [CompactSpace A] [CompleteSpace E]
    (h : AsymptoticModulus F) (hd : DenseRange d)
    {K : ℕ → Set E} (hk : ∀ i, IsCompact (K i)) (hv : ∀ n i, F n (d i) ∈ K i) :
    ∃ f : C(A,E), ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoUniformly (F ∘ φ) f atTop := by
  obtain ⟨g,_,φ,hφ,hg⟩ := (isCompact_univ_pi hk).tendsto_subseq
    (x := fun n i => F n (d i)) (fun n i _ => hv n i)
  have h' := h.subseq hφ
  have hu := h'.uniform hd (g := g) (tendsto_pi_nhds.mp hg)
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hu.cauchySeq (mem_univ x))
  exact ⟨⟨f,h'.continuous hf⟩,φ,hφ,tendstoUniformlyOn_univ.mp
    (hu.tendstoUniformlyOn_of_tendsto (fun x _ => hf x))⟩

end Kawasaki
