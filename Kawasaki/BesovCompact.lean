import Kawasaki.SmoothApprox
import Kawasaki.LittleGrid
import Kawasaki.GridNorm

/-! §2, l:negembed. A closed large-Besov ball is compact in the
coordinate topology. On that ball the inclusion in any strictly weaker
little space is a uniform limit of continuous finite-rank maps. -/
open MeasureTheory Filter Real Finset
open scoped Topology
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {s a t B : ℝ} {u : Spectrum}

theorem BesovBound.block_le (hu : BesovBound ρ s u B) (j : ℕ) :
    ‖block ρ j u‖ ≤ dyadicWeight (-s) j * B := by
  rw [weight_neg,le_inv_mul_iff₀ (weight_pos _ _)]
  exact hu j

theorem BesovBound.weaker (hu : BesovBound ρ s u B) (ht : t ≤ s) :
    BesovBound ρ t u B := by
  intro j
  have he : dyadicWeight t j ≤ dyadicWeight s j := by
    rw [weight_rpow,weight_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) ht
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans (hu j)

theorem BesovBound.coeff_le (hu : BesovBound ρ s u B) (h : Cutoff ρ) (k : Frequency) :
    ‖u k‖ ≤ coefficientCost s k * B := by
  conv_lhs => rw [← h.coeff_recover u (modeLevel k) (modeLevel_covers k)]
  rw [coefficientCost, sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ =>
    (fourierT_le _ _).trans (hu.block_le j))

def besovBall (ρ : Plane → ℝ) (s B : ℝ) := {u : Spectrum | BesovBound ρ s u B}

theorem besovBall_closed (ρ : Plane → ℝ) (s B : ℝ) : IsClosed (besovBall ρ s B) := by
  have he : besovBall ρ s B = ⋂ j, {u | blockSize ρ s u j ≤ B} := by
    ext u
    simp only [besovBall,Set.mem_setOf_eq,BesovBound,Set.mem_iInter]
  rw [he]
  exact isClosed_iInter fun j => isClosed_le
    (continuous_const.mul (block_cont ρ j).norm) continuous_const

variable (h : Cutoff ρ)

theorem Cutoff.compact_ball (h : Cutoff ρ) (s B : ℝ) : IsCompact (besovBall ρ s B) := by
  apply (isCompact_pi_infinite (fun k =>
    isCompact_closedBall (0:ℂ) (coefficientCost s k*B))).of_isClosed_subset
      (besovBall_closed ρ s B)
  intro u hu k
  rw [Metric.mem_closedBall,dist_zero_right]
  exact BesovBound.coeff_le hu h k

theorem weaker_mem (ht : t < s) (hu : BesovBound ρ s u B) : u ∈ Set.range (coeff h t) := by
  apply (little_iff_vanish h).mpr
  simpa only [sub_sub_cancel] using hu.vanishing (sub_pos.mpr ht)

def includeBall (ht : t < s) (B : ℝ) (v : besovBall ρ s B) : Little h t :=
  Classical.choose (weaker_mem h ht v.property)

theorem includeBall_coeff (ht : t < s) (v : besovBall ρ s B) :
    coeff h t (includeBall h ht B v) = v := Classical.choose_spec (weaker_mem h ht v.property)

theorem includeBall_uniform (ht : t < s) (B : ℝ) :
    TendstoUniformly (fun J (v : besovBall ρ s B) => smoothApprox h t J v)
      (includeBall h ht B) atTop := by
  have hs : 0 < s-t := sub_pos.mpr ht
  have hz : Tendsto (fun J : ℝ => (1+h.smoothC)*((2/J)^(s-t)*B)) atTop (𝓝 0) := by
    have he := (tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
    simpa only [id,Real.zero_rpow hs.ne',zero_mul,mul_zero] using
      (((he.rpow_const (Or.inr hs.le)).mul_const B).const_mul (1+h.smoothC))
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop 1,hz.eventually (gt_mem_nhds hε)] with J hJ hh
  intro v
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hh
  apply little_of_bound
  rw [coeff_sub,includeBall_coeff,smooth_coeff h _ (by linarith : 0 < J)]
  simpa only [sub_sub_cancel] using h.smooth_loss hJ hs
    (show BesovBound ρ s v B from v.property)

theorem includeBall_cont (ht : t < s) (B : ℝ) : Continuous (includeBall h ht B) :=
  (includeBall_uniform h ht B).continuous
    (Eventually.frequently (Eventually.of_forall fun J =>
      (smooth_cont h t J).comp continuous_subtype_val))

theorem compact_embedding (ht : t < s) (B : ℝ) :
    IsCompact {v : Little h t | BesovBound ρ s (coeff h t v) B} := by
  haveI : CompactSpace (besovBall ρ s B) := isCompact_iff_compactSpace.mp (h.compact_ball s B)
  have he : {v : Little h t | BesovBound ρ s (coeff h t v) B} =
      Set.range (includeBall h ht B) := by
    ext v
    constructor
    · intro hv
      refine ⟨⟨coeff h t v,hv⟩,coeff_injective h t ?_⟩
      rw [includeBall_coeff]
    · rintro ⟨u,rfl⟩
      rw [Set.mem_setOf_eq, includeBall_coeff]
      exact u.property
  rw [he]
  exact isCompact_range (includeBall_cont h ht B)

end Kawasaki
