import Kawasaki.Vanishing

/-! §2, l:smoothapprox and lem:fourier-borel (i). All the criteria
apply to arbitrary complex coefficient sequences. -/
open Filter Real
open scoped Topology
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {s η M : ℝ} {u : Spectrum}

theorem dyadic_top : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

theorem decay_loss (hη : 0 < η) :
    Tendsto (fun j : ℕ => ((2:ℝ)^j)⁻¹ ^ η) atTop (𝓝 0) := by
  simpa only [Pi.inv_apply, Real.zero_rpow hη.ne'] using
    dyadic_top.inv_tendsto_atTop.rpow_const (Or.inr hη.le)

theorem BesovBound.vanishing (hu : BesovBound ρ s u M) (hη : 0 < η) :
    Vanishing ρ (s-η) u := by
  apply squeeze_zero (blockSize_nonneg _ _ _)
    (g := fun j => ((2:ℝ)^j)⁻¹ ^ η * M)
  · intro j
    rw [blockSize_loss]
    exact mul_le_mul_of_nonneg_left (hu _) (by positivity)
  simpa only [zero_mul] using (decay_loss hη).mul_const M

variable (h : Cutoff ρ)

theorem smooth_weak (s : ℝ) (u : Spectrum) (k : Frequency) :
    Tendsto (fun J => coeff h s (smoothApprox h s J u) k) atTop (𝓝 (u k)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (freqLen k)] with J hJ hk
  rw [smooth_coeff h s hJ, cutSpectrum, h.one hJ hk, Complex.ofReal_one, one_mul]

theorem fourier_borel_iff :
    u ∈ Set.range (coeff h s) ↔ CauchySeq (fun n : ℕ => smoothApprox h s (2^n) u) := by
  apply cutoff_membership (coeff_cont h s) (fun i => (smooth_weak h s u i).comp dyadic_top)
  rintro v rfl
  exact (smooth_tendsto h s v).comp dyadic_top

theorem little_iff_smooth :
    u ∈ Set.range (coeff h s) ↔ SmoothLimit ρ s u := by
  constructor
  · rintro ⟨v,rfl⟩
    exact (vanish_iff_smooth h).mp (little_vanish h s v)
  intro hl
  apply (fourier_borel_iff h).mpr
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (dyadic_top.eventually (hl (ε/3) (by positivity)))
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (show ε/3 + ε/3 < ε by linarith)
  apply little_of_bound
  rw [coeff_sub, smooth_coeff h s (by positivity), smooth_coeff h s (by positivity)]
  simpa only [sub_sub_sub_cancel_left] using (hN n hn).sub (hN m hm)

theorem little_iff_vanish :
    u ∈ Set.range (coeff h s) ↔ Vanishing ρ s u :=
  (little_iff_smooth h).trans (vanish_iff_smooth h).symm

theorem weaker_little (hu : BesovBound ρ s u M) (hη : 0 < η) :
    ∃ v : Little h (s-η), coeff h (s-η) v = u ∧
      ∀ J : ℝ, 1 ≤ J → ‖v - smoothApprox h (s-η) J u‖ ≤ (1+h.smoothC)*((2/J)^η*M) := by
  obtain ⟨v,hv⟩ := (little_iff_vanish h).mpr (hu.vanishing hη)
  refine ⟨v,hv,fun J hJ => ?_⟩
  apply little_of_bound
  rw [coeff_sub,hv,smooth_coeff h _ (by linarith : 0 < J)]
  exact h.smooth_loss hJ hη hu

end Kawasaki
