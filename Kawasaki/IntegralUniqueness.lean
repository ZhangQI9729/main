import Kawasaki.PointDifference

/-! Integral comparison for a nonnegative density with an L¹
coefficient. A closedness argument continues equality up to T. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}

variable {f g : ℝ → ℝ} {T : ℝ}

def total (f : ℝ → ℝ) (t : ℝ) := ∫ r in Ioc 0 t, f r

theorem total_cont (hT : 0 ≤ T) (hi : Integrable f (timeLaw T)) :
    ContinuousOn (total f) (Icc 0 T) := by
  have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hi
  have hc := intervalIntegral.continuousOn_primitive_interval' (a := 0) hh (by simp)
  rw [uIcc_of_le hT] at hc
  exact hc.congr fun r hr => (intervalIntegral.integral_of_le hr.1).symm

theorem total_split (hi : Integrable f (timeLaw T)) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    total f t = total f s + ∫ r in Ioc s t, f r := by
  unfold total
  rw [← Ioc_union_Ioc_eq_Ioc hs hst]
  exact setIntegral_union (Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _)))
    measurableSet_Ioc (hi.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right
    (hst.trans ht)) le_rfl)) (hi.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hs ht) le_rfl))

theorem total_mono (hi : Integrable f (timeLaw T)) (hp : ∀ r, 0 ≤ f r)
    (hst : s ≤ t) (ht : t ≤ T) : total f s ≤ total f t :=
  setIntegral_mono_set (hi.mono_measure (Measure.restrict_mono
    (Ioc_subset_Ioc_right ht) le_rfl)) (ae_of_all _ hp)
    (Eventually.of_forall fun _ hr => Ioc_subset_Ioc_right hst hr)

theorem total_zero (hT : 0 ≤ T) (hi : Integrable f (timeLaw T)) (hp : ∀ r, 0 ≤ f r)
    (hj : Integrable g (timeLaw T)) (hq : ∀ r, 0 ≤ g r)
    (hb : ∀ᵐ r ∂timeLaw T, f r ≤ g r * total f r) :
    total f T = 0 := by
  let S := (total f) ⁻¹' {0}
  have h₀ : (0:ℝ) ∈ S := by simp [S,total]
  have hc : IsClosed (S ∩ Icc 0 T) := by
    rw [inter_comm]
    exact (total_cont hT hi).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  apply hc.mem_of_ge_of_forall_exists_gt h₀ hT
  rintro s ⟨hs,h₁,h₂⟩
  change total f s = 0 at hs
  have hu : 𝓝[>] s ≤ 𝓝[Icc 0 T] s :=
    nhdsWithin_le_of_mem (mem_of_superset (Icc_mem_nhdsGT h₂) (Icc_subset_Icc_left h₁))
  have hv : ∀ᶠ t in 𝓝[>] s, total g t < total g s + 1 :=
    (Tendsto.mono_left (total_cont hT hj s ⟨h₁,h₂.le⟩) hu).eventually
      (gt_mem_nhds (lt_add_one _))
  obtain ⟨t,ht,hst,hT'⟩ := (hv.and (Ioc_mem_nhdsGT h₂ : ∀ᶠ t in 𝓝[>] s, t ∈ Ioc s T)).exists
  refine ⟨t,?_,hst,hT'⟩
  have hm : volume.restrict (Ioc s t) ≤ timeLaw T :=
    Measure.restrict_mono (Ioc_subset_Ioc h₁ hT') le_rfl
  have he : total f t ≤ (∫ r in Ioc s t, g r)*total f t := by
    conv_lhs => rw [total_split hi h₁ hst.le hT',hs,zero_add]
    rw [← integral_mul_const]
    refine integral_mono_ae (hi.mono_measure hm) ((hj.mono_measure hm).mul_const _) ?_
    filter_upwards [hb.filter_mono (ae_mono hm),ae_restrict_mem measurableSet_Ioc] with r hr hr'
    exact hr.trans (mul_le_mul_of_nonneg_left (total_mono hi hp hr'.2 hT') (hq r))
  rw [total_split hj h₁ hst.le hT'] at ht
  change total f t = 0
  refine le_antisymm (le_of_not_gt ?_) (integral_nonneg hp)
  intro hpos
  exact (not_lt.mpr he) (mul_lt_of_lt_one_left hpos (by linarith))

end Kawasaki.Comparison

