import Kawasaki.EnergyMixedEstimate

/-! Trilinear continuity and control of the projection error. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {a d : ℝ} {φ₁ : ℕ → ℕ}

theorem dot_telescoping (e a b c d z : Grid N → ℝ) :
    dot (e*a*b) z - dot (e*c*d) z =
      dot (e*(a-c)*b) z + dot (e*c*(b-d)) z := by
  simp only [dot,gridPair,← mul_sub,← mul_add,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,Pi.mul_apply,Pi.sub_apply]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem TestBound.mixed (h : TestBound ρ C) (hp : H1 p) (hq : H1 q)
    (hz : RealSpectrum (data z)) (hm : 0 < m) (M L : ℝ) (i : RealMode) :
    |mixedAt ρ M L m i p q (data z)| ≤ mixedCost H C i * ‖z‖ * hSize M p * hSize L q := by
  apply le_of_tendsto (mixedGrid_limit hz M L m i p q).abs
  filter_upwards [eventually_ge_atTop m,Reversal.eventual_cut i] with J hj hi
  have hb := h.mixed_grid (hm.trans_le hj) (cut_subset (by omega) hi) hz
    (nodes ρ m (quadN J) (spectrum M p)) (nodes ρ m (quadN J) (spectrum L q))
  have hn := mul_nonneg (h.mixed_nonneg H i) (norm_nonneg z)
  have he : 2*m ≤ quadN J := by unfold quadN; omega
  exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hp.nodes_one H hm he M) hn)
    (hq.nodes_one H hm he L) (one_nonneg _) (mul_nonneg hn (hSize_nonneg _ _)))

theorem TestBound.mixed_gap (h : TestBound ρ C) (hp : H1 p) (hq : H1 q)
    (hz : RealSpectrum (data z)) (hR : 0 < R) (hm : R ≤ m) (hn : R ≤ n)
    (M L : ℝ) (i : RealMode) :
    |mixedAt ρ M L m i p q (data z) - mixedAt ρ M L n i p q (data z)| ≤
      mixedCost H C i * ‖z‖ * hTail R p * hSize L q +
      mixedCost H C i * ‖z‖ * hSize M p * hTail R q := by
  apply le_of_tendsto ((mixedGrid_limit hz M L m i p q).sub
    (mixedGrid_limit hz M L n i p q)).abs
  filter_upwards [eventually_ge_atTop (m+n),Reversal.eventual_cut i] with J hj hi
  have hj' : 0 < J := by omega
  have hu : 2*m ≤ quadN J := by unfold quadN; omega
  have hv : 2*n ≤ quadN J := by unfold quadN; omega
  have hh := h.mixed_grid hj' (cut_subset (by omega) hi) hz
  have hd := mul_nonneg (h.mixed_nonneg H i) (norm_nonneg z)
  simp only [mixedGrid,dot_telescoping]
  apply (abs_add_le _ _).trans
  refine add_le_add ((hh _ _).trans ?_) ((hh _ _).trans ?_)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (hp.nodes_gap H hR hm hn hu hv M) hd)
      (hq.nodes_one H (hR.trans_le hm) hu L) (one_nonneg _) (mul_nonneg hd (sqrt_nonneg _))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hp.nodes_one H (hR.trans_le hn) hv M) hd)
    (hq.nodes_gap H hR hm hn hu hv L) (one_nonneg _) (mul_nonneg hd (hSize_nonneg _ _))

end Kawasaki.Energy

