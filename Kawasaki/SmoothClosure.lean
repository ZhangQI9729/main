import Kawasaki.RapidBlocks

/-! Identify the paper's closure of smooth torus functions with the
closed span used to build the separable Banach space. The equality is
inside the ambient weighted-block sup norm. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Kawasaki

def smoothBlocks (ρ : Plane → ℝ) (s : ℝ) : Set BlockSpace :=
  {b | ∃ f : C(Torus,ℂ), SmoothT f ∧ ∀ j x,
    b (j,x) = (dyadicWeight s j : ℂ) * block ρ j (fourierT f) x}

variable {ρ : Plane → ℝ} (h : Cutoff ρ) (s : ℝ)

theorem smooth_realization {f : C(Torus,ℂ)} (hf : SmoothT f) :
    ∃ v : Little h s, coeff h s v = fourierT f ∧ (v : BlockSpace) ∈ smoothBlocks ρ s := by
  obtain ⟨v,hv⟩ := hf.rapid.little h s
  refine ⟨v,hv,f,hf,fun j x => ?_⟩
  change piece h s j v x = _
  rw [piece_eq,hv]; rfl

theorem smooth_closed_span : closure (smoothBlocks ρ s) = (little h s : Set BlockSpace) := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (polySpan h s).isClosed_topologicalClosure
    rintro b ⟨f,hf,hb⟩
    obtain ⟨v,hv,_⟩ := smooth_realization h s hf
    have he : b = (v : BlockSpace) := by
      apply DFunLike.coe_injective
      funext p
      obtain ⟨j,x⟩ := p
      change b (j,x) = piece h s j v x
      rw [hb,piece_eq,hv]; rfl
    exact he.symm ▸ v.property
  · intro b hb
    let v : Little h s := ⟨b,hb⟩
    obtain ⟨S,u,hcov,ht⟩ := dense_poly h s v
    refine mem_closure_iff_seq_limit.mpr ⟨fun n => (encode h s (S n) (u n) : BlockSpace),
      fun n => ?_,tendsto_subtype_rng.mp ht⟩
    refine ⟨trigSum (S n) (u n),trigSum_smooth _ _,fun j x => ?_⟩
    have he : fourierT (trigSum (S n) (u n)) = u n := by
      funext k
      rw [fourierT_sum]
      split
      · rfl
      · rename_i hk; exact (hcov _ _ hk).symm
    change piece h s j (encode h s (S n) (u n)) x = _
    rw [piece_finite h s (hcov n),he]; rfl

end Kawasaki
