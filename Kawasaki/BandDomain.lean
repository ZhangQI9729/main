import Kawasaki.RowMaximum

/-! Admissibility of spectrally bounded tests under linear
relaxation and a uniform jump size from absolute symbol summability. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}

theorem band_domain (hk : K.TranslationInvariant) (h : Stable K Q θ) :
    RowDomain K Q θ (bandBox N) := by
  refine ⟨band_compact _,fun _ hu => hu.1,fun u hu => ?_⟩
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ freqBox N,
      intensity (direction u (relax K Q θ u) t) (index N i) ≤ 1 := by
    apply (eventually_all_finset _).mpr
    intro i hi
    by_cases he : i = 0
    · subst i
      simp only [intensity_step hk,intensity_zero hu.1,mul_zero,zero_le_one]
      exact Eventually.of_forall fun _ => trivial
    have ha := h i hi he
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr ha))] with t ht hlt
    have hv := (lt_div_iff₀ ha).mp (Set.mem_Iio.mp hlt)
    rw [intensity_step hk]
    exact (mul_le_of_le_one_left (intensity_nonneg _ _) (pow_le_one₀
      (sub_nonneg.mpr hv.le) (sub_le_self _ (mul_nonneg (Set.mem_Ioi.mp ht).le ha.le)))).trans
      (hu.2 i hi)
  filter_upwards [hp] with t ht
  exact ⟨by rw [relax_step]; exact lin_center hu.1 _ _ _,ht⟩

theorem band_small (hd : 0 < δ) (hu : u ∈ bandBox N)
    (hl : ∑ k, |K.symbol k| ≤ Fintype.card (Grid N)*δ*R)
    (hk : K.TranslationInvariant) (x : Grid N) :
    |loading K δ u x| ≤ R := by
  have hn : (0:ℝ) < Fintype.card (Grid N) := by positivity
  rw [loading,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  apply (hat_sup _ _).trans
  rw [sum_index] at hl
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum,show Fintype.card (Grid N)*(R*δ) = Fintype.card (Grid N)*δ*R by ring]
  apply le_trans _ hl
  apply sum_le_sum
  intro i hi
  have he := hu.2 i hi
  rw [intensity_hat,← mul_pow] at he
  have h₀ : (Fintype.card (Grid N):ℝ)*‖hat u i‖ ≤ 1 := by nlinarith
  rw [hat_apply hk,norm_mul,Complex.norm_real,norm_eq_abs,mul_left_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) h₀

theorem band_covariance (h : Stable K Q θ) (hu : u ∈ bandBox N) :
    covariance K Q θ u ≤ ∑ i ∈ freqBox N, K.auxVariance Q θ i :=
  sum_le_sum fun i hi => mul_le_of_le_one_left (h.nonneg hi) (hu.2 i hi)

theorem site_band (N : ℕ) (x : Grid N) (r : ℝ) (hr : |r| ≤ 1) :
    (fun i => r*((if i = x then 1 else 0) - 1/Fintype.card (Grid N))) ∈ bandBox N := by
  have hn : (Fintype.card (Grid N):ℝ) ≠ 0 := by positivity
  let u (i : Grid N) : ℝ := r*((if i = x then 1 else 0) - 1/Fintype.card (Grid N))
  have hz : ∑ i, u i = 0 := by
    simp only [u,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one_div_cancel hn]
    simp
  refine ⟨hz,fun i _ => ?_⟩
  change intensity u (index N i) ≤ 1
  by_cases he : index N i = 0
  · rw [he,Chaos.intensity,Chaos.symbol]
    simp [← Complex.ofReal_sum,hz]
  have hs : symbol u (index N i) = (r:ℂ)*mode (index N i) x := by
    simp only [Chaos.symbol,u,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_natCast,apply_ite Complex.ofReal,Complex.ofReal_zero,
      mul_assoc,sub_mul,sum_sub_distrib,← mul_sum,mode_sum,if_neg he]
    simp
  rw [Chaos.intensity,hs,norm_mul,Complex.norm_real,Real.norm_eq_abs,mode_norm,mul_one]
  exact pow_le_one₀ (abs_nonneg _) hr

end Kawasaki.Auxiliary
