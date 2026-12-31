import Kawasaki.ProductDifference

/-! §2, e:prod. Smooth approximation transfers the estimates to
the little spaces. The result includes strong continuity of the product. -/
open Filter Finset Real
open scoped ContDiff Topology
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {s t C A B : ℝ} {u w : Spectrum} {f g : C(Torus,ℂ)}

theorem SmoothT.mul (hf : SmoothT f) (hg : SmoothT g) : SmoothT (f*g) :=
  ContDiff.mul hf hg

theorem fourierT_trig {S : Finset Frequency} (hu : covers S u) : fourierT (trigSum S u) = u := by
  funext k
  rw [fourierT_sum]
  split
  · rfl
  · rename_i hk; exact (hu _ hk).symm

theorem Cutoff.smooth_product_vanish (h : Cutoff ρ) {J : ℝ} (hJ : 0 < J)
    (s : ℝ) (u w : Spectrum) :
    Vanishing ρ s (productCoeff ρ (cutSpectrum ρ J u) (cutSpectrum ρ J w)) := by
  let S := freqBox ⌈2*J⌉₊
  have hf := trigSum_smooth S (cutSpectrum ρ J u)
  have hg := trigSum_smooth S (cutSpectrum ρ J w)
  have he := h.product_smooth hf hg
  rw [fourierT_trig (h.cut_covers hJ _),fourierT_trig (h.cut_covers hJ _)] at he
  rw [he]
  exact (little_iff_vanish h).mp ((hf.mul hg).rapid.little h s)

namespace ProductRule
variable (r : ProductRule s t C) (h : Cutoff ρ)
include r h

theorem smooth_convergence (hu : BesovBound ρ s u A) (hw : BesovBound ρ t w B)
    (hv : Vanishing ρ s u) (hz : Vanishing ρ t w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J : ℝ in atTop, BesovBound ρ t
      (productCoeff ρ u w - productCoeff ρ (cutSpectrum ρ J u) (cutSpectrum ρ J w)) ε := by
  have ha := hu.nonneg
  have hb := hw.nonneg
  have hc := h.smoothC_pos
  have hr := r.pos
  let K := 2*h.smoothC*C*(B+h.smoothC*A)
  have hk : 0 ≤ K := by unfold K; positivity
  let δ := ε/(K+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_ge_atTop 1, (vanish_iff_smooth h).mp hv δ hd,
    (vanish_iff_smooth h).mp hz δ hd] with J hJ hu' hw'
  have huJ : BesovBound ρ s (cutSpectrum ρ J u) (h.smoothC*A) :=
    fun j => (h.blockSize_cut hJ _ _ _).trans (mul_le_mul_of_nonneg_left (hu j) hc.le)
  have hwJ : BesovBound ρ t (cutSpectrum ρ J w) (h.smoothC*B) :=
    fun j => (h.blockSize_cut hJ _ _ _).trans (mul_le_mul_of_nonneg_left (hw j) hc.le)
  apply (r.stability h hu huJ hw hwJ hu' hw').mono
  have hδ : δ*(K+1) = ε := div_mul_cancel₀ _ (by positivity)
  unfold K at hδ
  linarith

theorem vanishing (hu : BesovBound ρ s u A) (hw : BesovBound ρ t w B)
    (hv : Vanishing ρ s u) (hz : Vanishing ρ t w) :
    Vanishing ρ t (productCoeff ρ u w) := by
  apply vanishing_closed
  intro ε hε
  obtain ⟨J,hb,hp⟩ := ((r.smooth_convergence h hu hw hv hz hε).and (eventually_gt_atTop 0)).exists
  exact ⟨_,hb,h.smooth_product_vanish hp _ _ _⟩

theorem little_mem (v : Little h s) (z : Little h t) :
    productCoeff ρ (coeff h s v) (coeff h t z) ∈ Set.range (coeff h t) :=
  (little_iff_vanish h).mpr (r.vanishing h (little_bound h s v) (little_bound h t z)
    (little_vanish h s v) (little_vanish h t z))

def multiply (r : ProductRule s t C) (h : Cutoff ρ) (v : Little h s) (z : Little h t) :
    Little h t := (r.little_mem h v z).choose

theorem multiply_coeff (v : Little h s) (z : Little h t) :
    coeff h t (r.multiply h v z) = productCoeff ρ (coeff h s v) (coeff h t z) :=
  (r.little_mem h v z).choose_spec

theorem multiply_bound (v : Little h s) (z : Little h t) :
    ‖r.multiply h v z‖ ≤ 2*h.smoothC*C*‖v‖*‖z‖ := by
  apply little_of_bound
  rw [r.multiply_coeff]
  exact r.torus h (little_bound h s v) (little_bound h t z)

theorem multiply_diff (u v : Little h s) (w z : Little h t) :
    ‖r.multiply h u w - r.multiply h v z‖ ≤ 2*h.smoothC*C*(‖u-v‖*‖w‖+‖v‖*‖w-z‖) := by
  apply little_of_bound
  rw [coeff_sub,r.multiply_coeff,r.multiply_coeff]
  have ht := little_bound h s (u-v)
  have ht' := little_bound h t (w-z)
  rw [coeff_sub] at ht ht'
  exact r.stability h (little_bound h _ u) (little_bound h _ v)
    (little_bound h _ w) (little_bound h _ z) ht ht'

theorem multiply_continuous : Continuous (fun p : Little h s × Little h t => r.multiply h p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun q : Little h s × Little h t =>
      2*h.smoothC*C*(‖q.1-p.1‖*‖q.2‖+‖p.1‖*‖q.2-p.2‖))
    (fun q => norm_nonneg _) (fun q => r.multiply_diff h q.1 p.1 q.2 p.2) ?_
  have ht : Continuous (fun q : Little h s × Little h t =>
      2*h.smoothC*C*(‖q.1-p.1‖*‖q.2‖+‖p.1‖*‖q.2-p.2‖)) := by fun_prop
  simpa only [sub_self,norm_zero,zero_mul,mul_zero,add_zero] using ht.tendsto p

end ProductRule
end Kawasaki
