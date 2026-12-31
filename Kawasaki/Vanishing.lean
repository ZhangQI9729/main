import Kawasaki.SmoothBounds

/-! §2, l:smoothapprox. Closure criterion and compact-uniform approximation. -/
open MeasureTheory Finset Filter Real
open scoped Topology
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {s ε : ℝ} {u : Spectrum}

theorem vanishing_iff :
    Vanishing ρ s u ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, blockSize ρ s u j ≤ ε := by
  constructor
  · intro hu ε hε
    exact (show Tendsto _ _ _ from hu).eventually (ge_mem_nhds hε)
  intro hu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hu _ (half_pos hε)] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (blockSize_nonneg _ _ _ _)]
  exact hj.trans_lt (half_lt_self hε)

theorem blockSize_triangle (ρ : Plane → ℝ) (s : ℝ) (u w : Spectrum) (j : ℕ) :
    blockSize ρ s u j ≤ blockSize ρ s (u-w) j + blockSize ρ s w j := by
  rw [blockSize, blockSize, blockSize, block_sub, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) (weight_pos _ _).le

theorem vanishing_closed
    (h : ∀ ε : ℝ, 0 < ε → ∃ w, BesovBound ρ s (u-w) ε ∧ Vanishing ρ s w) :
    Vanishing ρ s u := by
  rw [vanishing_iff]
  intro ε hε
  obtain ⟨w,hb,hw⟩ := h _ (half_pos hε)
  filter_upwards [vanishing_iff.mp hw _ (half_pos hε)] with j hj
  exact (blockSize_triangle _ _ _ w j).trans (by linarith [hb j])

def SmoothLimit (ρ : Plane → ℝ) (s : ℝ) (u : Spectrum) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℝ in atTop, BesovBound ρ s (u-cutSpectrum ρ J u) ε

variable (h : Cutoff ρ)
include h

theorem finite_vanish (s : ℝ) {S : Finset Frequency} (hu : covers S u) :
    Vanishing ρ s u := by
  apply vanishing_iff.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (S.sup modeLevel)] with j hj
  have he : block ρ j u = 0 := by
    ext v
    rw [h.block_on hu, trigSum_eval, ContinuousMap.zero_apply]
    exact sum_eq_zero fun k hk => by
      rw [h.band_end ((le_sup (f := modeLevel) hk).trans_lt hj)]
      simp
  simpa only [blockSize,he,norm_zero,mul_zero] using hε.le

theorem little_vanish (s : ℝ) (v : Little h s) :
    Vanishing ρ s (coeff h s v) := by
  obtain ⟨S,w,hcov,ht⟩ := dense_poly h s v
  apply vanishing_closed
  intro ε hε
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  rw [dist_comm,dist_eq_norm] at hn
  refine ⟨w n,?_,finite_vanish h _ (hcov n)⟩
  have hb := (little_norm_le h s hε.le).mp hn.le
  rw [coeff_sub, coeff_finite h s (hcov n)] at hb
  exact hb

theorem compact_vanish {K : Set (Little h s)} (hK : IsCompact K) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ v ∈ K, blockSize ρ s (coeff h s v) j ≤ ε := by
  obtain ⟨t,_,ht,hsub⟩ := hK.finite_cover_balls (half_pos hε)
  have he : ∀ᶠ j in atTop, ∀ w ∈ t, blockSize ρ s (coeff h s w) j ≤ ε / 2 :=
    ht.eventually_all.mpr (fun w _ => vanishing_iff.mp (little_vanish h s w) _ (half_pos hε))
  filter_upwards [he] with j hj
  intro v hv
  obtain ⟨w,hw,hd⟩ := Set.mem_iUnion₂.mp (hsub hv)
  rw [Metric.mem_ball,dist_eq_norm] at hd
  have hb := little_bound h s (v-w)
  rw [coeff_sub] at hb
  exact (blockSize_triangle _ _ _ (coeff h s w) j).trans (by linarith [hb j, hj w hw])

theorem uniform_smooth {I : Type*} {f : I → Spectrum}
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ i, blockSize ρ s (f i) j ≤ ε)
    (hε : 0 < ε) :
    ∀ᶠ J : ℝ in atTop, ∀ i, BesovBound ρ s (f i-cutSpectrum ρ J (f i)) ε := by
  have hp := h.smoothC_pos
  let δ := ε / (1+h.smoothC)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨n, hn⟩ := eventually_atTop.1 (ht _ hd)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2*(2:ℝ)^n)] with J hJ hN
  intro i
  have eq : (1+h.smoothC)*δ = ε := by unfold δ; field_simp
  rw [← eq]
  apply h.smooth_tail hJ hd.le
  intro j hj
  apply hn j _ i
  by_contra! hj'
  linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj'.le]

theorem vanish_iff_smooth : Vanishing ρ s u ↔ SmoothLimit ρ s u := by
  constructor
  · intro hv ε hε
    have ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ _ : Unit, blockSize ρ s u j ≤ δ :=
      fun δ hδ => (vanishing_iff.mp hv _ hδ).mono fun _ hj _ => hj
    exact (uniform_smooth h (f := fun _ : Unit => u) ha hε).mono fun _ hb => hb ()
  intro hl
  apply vanishing_closed
  intro ε hε
  obtain ⟨J,hb,hp⟩ := ((hl ε hε).and (eventually_gt_atTop 0)).exists
  exact ⟨_,hb,finite_vanish h _ (h.cut_covers hp _)⟩

theorem compact_smooth {K : Set (Little h s)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun J v => smoothApprox h s J (coeff h s v)) id atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have ht : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ i : K, blockSize ρ s (coeff h s i) j ≤ δ :=
    fun _ hδ => (compact_vanish h hK hδ).mono fun _ hj i => hj _ i.property
  filter_upwards [uniform_smooth h (f := fun i : K => coeff h s i) ht (half_pos hε),
    eventually_gt_atTop 0] with J hj hJ
  intro v hv
  rw [id_eq,dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply little_of_bound
  rw [coeff_sub,smooth_coeff h s hJ]
  exact hj ⟨v,hv⟩

theorem smooth_tendsto (s : ℝ) (v : Little h s) :
    Tendsto (fun J => smoothApprox h s J (coeff h s v)) atTop (𝓝 v) :=
  (compact_smooth h (isCompact_singleton (x := v))).tendsto_at (Set.mem_singleton _)

end Kawasaki
