import Kawasaki.GridPowerErrors
import Kawasaki.WickPairError

/-! The finite Hermite translation identity, on both sides of the
cutoff, including all lower Wick degrees and the mean mode. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Chaos
namespace Ensemble
variable (S : Ensemble) {ρ : Plane → ℝ} {s t : ℝ} {q p j J n : ℕ}

def part (q j n : ℕ) (w : State (S.size n)) (x : Grid (S.size n)) :=
  (q.choose j:ℝ) * ((S.U n w ^ (q-j) * S.W j n w) x)

def cutPart (ρ : Plane → ℝ) (q j : ℕ) (i : ℕ × ℕ) (w : State (S.size i.2))
    (x : Grid (S.size i.2)) :=
  (q.choose j:ℝ) * ((S.cutU ρ i w ^ (q-j) * S.cutW ρ j i w) x)

theorem full_expansion (q : ℕ) :
    ∀ᶠ n in atTop, ∀ᵐ w ∂S.P n, (S.K n).gridWick S.d (1/2) (S.C n) q w.1 =
      ∑ j ∈ range (q+1), S.part q j n w := by
  filter_upwards [S.split] with n hn
  filter_upwards [hn] with w hw
  funext x
  change Kawasaki.H q (S.X n w x) (S.C n) = _
  rw [hw,Pi.add_apply,H_shift,sum_apply]
  simp only [part,W,wick,Pi.mul_apply,Pi.pow_apply,mul_assoc]

def error (ρ : Plane → ℝ) (q : ℕ) (i : ℕ × ℕ) (w : State (S.size i.2)) :=
  (S.K i.2).wickError ρ S.κ S.d (1/2) (S.C i.2) q i.1 w.1

theorem error_expansion (Ψ : ℕ → Plane → ℝ) (q : ℕ) :
    ∀ᶠ i in iter, ∀ᵐ w ∂S.joint i, S.error (Ψ i.1) q i w =
      ∑ j ∈ range (q+1), (S.part q j i.2 w - S.cutPart (Ψ i.1) q j i w) := by
  filter_upwards [iter_snd.eventually (S.full_expansion q),iter_snd.eventually S.split] with i ha hb
  filter_upwards [ha,hb] with w hu hv
  rw [error,Kac.wickError,hu,sum_sub_distrib]
  congr 1
  funext x
  change Kawasaki.H q (gridCut (Ψ i.1) i.1 (S.X i.2 w) x) _ = _
  rw [hv,gridCut_add,Pi.add_apply,H_shift,sum_apply]
  simp only [cutPart,cutU,cutW,gridCutWick,Pi.mul_apply,Pi.pow_apply,mul_assoc]

namespace Regular
variable {S} (h : S.Regular) (H : Cutoff ρ) (hs : 0 < s)
include h H hs

theorem full_mom (hq : q ≤ 3) :
    GridMom atTop S.P ρ (-s) (fun n w => (S.K n).gridWick S.d (1/2) (S.C n) q w.1) := by
  let a := min s (1/8)
  have ha : 0 < a := by unfold a; positivity
  have ht : a < 1/4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hx (j : ℕ) (hj : j ∈ range (q+1)) : GridMom atTop S.P ρ (-a) (S.part q j) := by
    rw [mem_range] at hj
    exact (((h.full H).power H (by norm_num) S.hn (q-j)).product
      (S.noise_mom H ha (by omega : j ≤ 3)) H ha ht S.hn).mul_const _
  exact ((GridMom.sum _ hx).congr (S.full_expansion q)).weaken (neg_le_neg (min_le_left _ _))

theorem full_error {Ψ : ℕ → Plane → ℝ} (G : ∀ j, Cutoff (Ψ j)) (hq : q ≤ 3) :
    GridFade iter S.joint ρ (-s) (fun i => S.error (Ψ i.1) q i) := by
  let a := min s (1/8)
  have ha : 0 < a := by unfold a; positivity
  have ht : a < 1/4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hg : GridMom iter S.joint ρ (1/4) (fun i w => S.U i.2 w) := (h.full H).comp iter_snd
  have hx (j : ℕ) (hj : j ∈ range (q+1)) :
      GridFade iter S.joint ρ (-a) (fun i w => S.part q j i.2 w - S.cutPart (Ψ i.1) q j i w) := by
    rw [mem_range] at hj
    have hj' : j ≤ 3 := by omega
    have he := GridFade.difference (hg.power H (by norm_num) S.size_iter (q-j))
      (GridFade.power hg (h.tail G H) H (by norm_num) S.size_iter (q-j))
      (S.noise_cut G H ha hj') (S.noise_error G H ha hj') H ha ht S.size_iter
    apply (he.mul_const (q.choose j)).congr
    refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
    funext x
    simp only [part,cutPart,Pi.sub_apply,mul_sub]
  exact ((GridFade.sum _ hx).congr (S.error_expansion Ψ q)).weaken (neg_le_neg (min_le_left _ _))

end Regular
end Ensemble
end Kawasaki.Auxiliary
