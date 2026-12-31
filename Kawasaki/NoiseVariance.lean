import Kawasaki.CutoffComparison

/-! Replace the smoothed grid variance by its continuum counterpart.
The variance correction in degree three is a scalar times the smoothed
first power. Its moments are controlled before changing the variance. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Chaos
namespace Ensemble
variable (S : Ensemble) {ρ : Plane → ℝ} {s t : ℝ} {q p j J n : ℕ}

def cutW (ρ : Plane → ℝ) (q : ℕ) (i : ℕ × ℕ) (w : State (S.size i.2)) :=
  gridCutWick ρ q i.1 (smoothVariance ρ S.κ i.1) (S.Z i.2 w)

theorem noise_mom (H : Cutoff ρ) (hs : 0 < s) (hq : q ≤ 3) :
    GridMom atTop S.P ρ (-s) (S.W q) := by
  by_cases hp : 0 < q
  · exact GridMom.of_ext H (S.wick_ext H hs hq hp)
  rw [show q = 0 by omega]
  exact GridMom.one H _

theorem noise_iter (H : Cutoff ρ) (hs : 0 < s) (hq : q ≤ 3) :
    GridMom iter S.joint ρ (-s) (fun i w => S.W q i.2 w) :=
  (S.noise_mom H hs hq).comp iter_snd

variable {Ψ : ℕ → Plane → ℝ} (G : ∀ j, Cutoff (Ψ j))
include G

theorem noise_pre (H : Cutoff ρ) (hs : 0 < s) (hq : q ≤ 3) :
    GridFade iter S.joint ρ (-s) (fun i => S.diffZ (Ψ i.1) q i) := by
  let C := 6*64^|-s| * (3 * (64^|-s| * (2*H.smoothC)))
  apply ((S.wick_diff_ext G hs hq).mul (Moments.const C)).mono
  refine Eventually.of_forall fun i => ae_of_all _ fun w => ?_
  rw [abs_of_nonneg (gn_pos _ _ _),mul_comm ‖_‖]
  exact (H.compare_grid (G i.1) _ _).trans (le_abs_self _)

theorem cut_first (H : Cutoff ρ) (hs : 0 < s) :
    GridMom iter S.joint ρ (-s) (fun i => S.cutW (Ψ i.1) 1 i) := by
  apply ((S.noise_iter H hs (show 1 ≤ 3 by decide)).sub
    (S.noise_pre G H hs (show 1 ≤ 3 by decide)).bounded).congr
  refine Eventually.of_forall fun i => ae_of_all _ fun w => ?_
  funext x
  simp [W,diffZ,cutW,wick,noiseError,gridCutWick]

theorem noise_error (H : Cutoff ρ) (hs : 0 < s) (hq : q ≤ 3) :
    GridFade iter S.joint ρ (-s) (fun i w => S.W q i.2 w - S.cutW (Ψ i.1) q i w) := by
  have h := S.noise_pre G H hs hq
  have hv : Fading iter S.joint (fun i _ =>
      cutVar (S.K i.2) (S.Q i.2) (Ψ i.1) i.1 - smoothVariance (Ψ i.1) S.κ i.1) :=
    Fading.scalar (S.var_diff G)
  interval_cases q
  · exact h
  · exact h
  · have hb : GridMom iter S.joint ρ (-s) (fun i _ => (1 : Grid (S.size i.2) → ℝ)) :=
      GridMom.one H _
    apply (h.sub (GridFade.scalar hb hv)).congr
    refine Eventually.of_forall fun i => ae_of_all _ fun w => ?_
    funext x
    simp only [diffZ,noiseError,W,wick,cutW,gridCutWick,H_two,Pi.sub_apply,Pi.one_apply]
    ring
  · apply (h.sub ((GridFade.scalar (S.cut_first G H hs) hv).mul_const 3)).congr
    refine Eventually.of_forall fun i => ae_of_all _ fun w => ?_
    funext x
    simp only [diffZ,noiseError,W,wick,cutW,gridCutWick,H_three,H_one,Pi.sub_apply]
    ring

theorem noise_cut (H : Cutoff ρ) (hs : 0 < s) (hq : q ≤ 3) :
    GridMom iter S.joint ρ (-s) (fun i => S.cutW (Ψ i.1) q i) := by
  apply ((S.noise_iter H hs hq).sub (S.noise_error G H hs hq).bounded).congr
  exact Eventually.of_forall fun _ => ae_of_all _ fun _ => (sub_sub_cancel _ _).symm

end Ensemble
end Kawasaki.Auxiliary
