import Kawasaki.EnergyCubeResidual

/-! Wick identification for decoded paths in L¹ of time. -/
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
variable {F G : ℝ → ℝ} {P Q : ℝ → Rough H} {U V : Lp ℝ 1 (timeLaw T)}

theorem Ready.cube_limit (h : Ready M D χ T φ P Q) (hφ : StrictMono φ)
    (hc : 0 < χ) (i : RealMode) (he : ∀ s, unfoldPath ht X s = loc (P s)) :
    Tendsto (fun n => packedCube ht ρ D M (φ n) i X) atTop
      (𝓝 ((h.mode_int i).toL1 _)) := by
  have ha := h.res
  simp only [Vanish,residualSq,if_neg hc.ne'] at ha
  have hu := (ha.sqrt.mul_const (√T)).const_mul (modeWeight i)
  rw [sqrt_zero,zero_mul,mul_zero] at hu
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop 0),
    hφ.tendsto_atTop.eventually (Reversal.eventual_cut i)] with n hn hi
  have hm : MemLp (fun t => remainder D (φ n) (P t) (Q t)) 2 (timeLaw T) :=
    ((approx_lp hn h.cube).sub (time_cont_lp
      ((wickAt_cont H D 3 (φ n)).comp h.cont).continuousOn T)).mono_exponent (by norm_num)
  rw [packedCube,packed_dist]
  apply le_trans _ (mul_le_mul_of_nonneg_left (int_norm_bound hm ht) (modeWeight_nn i))
  rw [← integral_const_mul]
  have hI := time_int (cubicPath_cont ht ρ D M (φ n) i X) T
  refine integral_mono_ae (hI.sub (h.mode_int i)).abs
    (((hm.integrable (by norm_num)).norm).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp only [cubicPath,he,cubicAt_loc (h.mass s (Ioc_subset_Icc_self hs))]
  exact mode_error hi hn _ _ _

end Kawasaki.Energy

