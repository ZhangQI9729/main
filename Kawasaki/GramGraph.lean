import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith

/-! Two families with the same real Gram matrix generate isometric
closed linear spans. Use the graph, allowing arbitrary dependencies
and uncountable index sets. -/
open Set Submodule
noncomputable section
namespace Kawasaki.Gram
variable {E F ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x : ι → E} {y : ι → F}

def graph (x : ι → E) (y : ι → F) := span ℝ (range fun i => (x i,y i))

theorem graph_inner (h : ∀ i j, inner ℝ (x i) (x j) = inner ℝ (y i) (y j))
    {u v : E × F} (hu : u ∈ graph x y) (hv : v ∈ graph x y) :
    inner ℝ u.1 v.1 = inner ℝ u.2 v.2 := by
  unfold graph at hu hv
  induction hu, hv using Submodule.span_induction₂ with
  | mem_mem u v hu hv =>
    obtain ⟨i,rfl⟩ := hu
    obtain ⟨j,rfl⟩ := hv
    exact h i j
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ => simp [inner_add_left,h₁,h₂]
  | add_right _ _ _ _ _ _ h₁ h₂ => simp [inner_add_right,h₁,h₂]
  | smul_left _ _ _ _ _ he => simp [real_inner_smul_left,he]
  | smul_right _ _ _ _ _ he => simp [real_inner_smul_right,he]

theorem closed_graph_norm (h : ∀ i j, inner ℝ (x i) (x j) = inner ℝ (y i) (y j))
    {u : E × F} (hu : u ∈ (graph x y).topologicalClosure) : ‖u.1‖ = ‖u.2‖ := by
  have hc : IsClosed {z : E × F | ‖z.1‖ = ‖z.2‖} :=
    isClosed_eq continuous_fst.norm continuous_snd.norm
  refine closure_minimal ?_ hc hu
  intro z hz
  change ‖z.1‖ = ‖z.2‖
  have he := graph_inner h hz hz
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg z.1,norm_nonneg z.2]

theorem isometry [CompleteSpace E] [CompleteSpace F]
    (h : ∀ i j, inner ℝ (x i) (x j) = inner ℝ (y i) (y j))
    (hd : (span ℝ (range x)).topologicalClosure = ⊤) :
    ∃ f : E →ₗᵢ[ℝ] F, ∀ i, f (x i) = y i := by
  let V := (graph x y).topologicalClosure
  haveI : CompleteSpace V := (graph x y).isClosed_topologicalClosure.completeSpace_coe
  let p : V →ₗᵢ[ℝ] E := ⟨(LinearMap.fst ℝ E F).comp V.subtype,fun z => by
    change ‖z.val.1‖ = ‖z.val‖
    rw [Prod.norm_def,closed_graph_norm h z.property,max_self]⟩
  let q : V →ₗᵢ[ℝ] F := ⟨(LinearMap.snd ℝ E F).comp V.subtype,fun z => by
    change ‖z.val.2‖ = ‖z.val‖
    rw [Prod.norm_def,closed_graph_norm h z.property,max_self]⟩
  let z (i : ι) : V := ⟨(x i,y i),le_topologicalClosure _ (subset_span (mem_range_self i))⟩
  have hp : Function.Surjective p := by
    apply (LinearMap.range_eq_top (f := p.toLinearMap)).mp
    refine top_unique ?_
    rw [← hd]
    refine topologicalClosure_minimal _ (span_le.mpr ?_) p.isometry.isClosedEmbedding.isClosed_range
    rintro _ ⟨i,rfl⟩
    exact ⟨z i,rfl⟩
  let e := LinearIsometryEquiv.ofSurjective p hp
  refine ⟨q.comp e.symm.toLinearIsometry,fun i => ?_⟩
  change q (e.symm (e (z i))) = y i
  rw [e.symm_apply_apply]; rfl

end Kawasaki.Gram
