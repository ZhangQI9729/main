import Kawasaki.EnergyLowDifference

/-! Construction of the real L⁴ representative by Cauchy convergence. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}

theorem filter_bound (H : Cutoff ρ) (m n : ℕ) (p : Phase) (i : RealMode) :
    rate i * (filterDiff ρ m n p i)^2 ≤ modeCost p i := by
  simp only [filterDiff,Pi.sub_apply,row,spectrum_read,← sub_mul,modeCost,mul_pow]
  have hu (j : ℕ) : filterMode ρ j i ∈ Icc (0:ℝ) 1 := ⟨H.nonneg _,H.cut_le_one _ _⟩
  have hh : |filterMode ρ m i-filterMode ρ n i| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [(hu m).1,(hu m).2,(hu n).1,(hu n).2]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,one_pow] at hs
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hs) (rate_pos _).le

theorem H1.high (h : H1 p) (H : Cutoff ρ) (hJ : 0 < J) (hm : J ≤ m) (hn : J ≤ n)
    (hR : J ≤ R) :
    grad R (filterDiff ρ m n p) ≤ gradFull p - ∑ i ∈ cut J, modeCost p i := by
  rw [le_sub_iff_add_le,grad]
  have hh : (∑ i ∈ cut R, rate i * filterDiff ρ m n p i ^ 2) =
      ∑ i ∈ cut R \ cut J, rate i * filterDiff ρ m n p i ^ 2 := by
    symm
    apply Finset.sum_subset Finset.sdiff_subset
    intro i hi hu
    have ht : i ∈ cut J := by_contra fun he => hu (Finset.mem_sdiff.mpr ⟨hi,he⟩)
    have hc (k : ℕ) (hk : J ≤ k) : filterMode ρ k i = 1 :=
      H.one (by exact_mod_cast hJ.trans_le hk) ((mem_cut.mp ht).trans (by exact_mod_cast hk))
    simp only [filterDiff,Pi.sub_apply,row,hc m hm,hc n hn,sub_self,
      zero_pow (by decide : 2 ≠ 0),mul_zero]
  rw [hh]
  apply le_trans (add_le_add_left (Finset.sum_le_sum (s := cut R \ cut J)
    (fun i _ => filter_bound H m n p i)) _)
  rw [Finset.sum_sdiff (cut_subset hR)]
  exact Summable.sum_le_tsum _ (fun _ _ => modeCost_nn _ _) h

def function4 (ρ : Plane → ℝ) (p : Phase) :=
  limUnder atTop (fun J => profile ρ J p)

theorem H1.converges (h : H1 p) (H : Cutoff ρ) :
    Tendsto (fun J => profile ρ J p) atTop (𝓝 (function4 ρ p)) := by
  suffices hc : CauchySeq fun J => profile ρ J p by
    obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hc
    rwa [function4,hg.limUnder_eq]
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hh : Tendsto (fun J => ∑ i ∈ cut J, modeCost p i) atTop (𝓝 (gradFull p)) :=
    (Summable.hasSum h).comp cut_cofinal
  have hs := ((hh.const_sub (gradFull p)).const_mul (2*fourthCost)).sqrt
  rw [sub_self,mul_zero,sqrt_zero] at hs
  obtain ⟨J,hJ,hb⟩ := ((eventually_gt_atTop 0).and (hs.eventually_lt_const hε)).exists
  refine ⟨J,fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hb
  exact le_sqrt_of_sq_le ((profile_grad H (hJ.trans_le hm) (hJ.trans_le hn)
    (by omega : 2*m ≤ 2*(m+n)) (by omega) p).trans
    (mul_le_mul_of_nonneg_left (h.high H hJ hm hn (by omega))
      (mul_nonneg (by norm_num) fourth_nn)))

end Kawasaki.Energy

