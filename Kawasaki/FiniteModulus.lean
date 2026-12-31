import Kawasaki.EquilibriumTails

/-! Simultaneous control of any finite family of coordinates and
the low-frequency part of the norm. -/
open MeasureTheory Filter Finset Real
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {T η r : ℝ}

theorem joint_modulus {I E : Type} [PseudoMetricSpace E] {Y : I → ∀ n, ℝ → Ω n → E}
    (h : ∀ i, Modulus μ (Y i) T) (S : Finset I) (hr : 0 < r) (hη : 0 < η) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ n in atTop, (μ n).real (⋃ i ∈ S, oscEvent (Y i n) T u r) ≤ η := by
  classical
  induction S using Finset.induction_on generalizing η with
  | empty =>
    refine ⟨1,zero_lt_one,Eventually.of_forall fun n => ?_⟩
    simpa using hη.le
  | @insert i S hi ih =>
    obtain ⟨u,hu,hu'⟩ := h i r hr _ (half_pos hη)
    obtain ⟨v,hv,hv'⟩ := ih (half_pos hη)
    refine ⟨min u v,lt_min hu hv,?_⟩
    filter_upwards [hu',hv'] with n hn hm
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
      ((measureReal_union_le _ _).trans ((add_le_add hn hm).trans_eq (add_halves η)))
    intro w hw
    obtain ⟨k,hk,hk'⟩ := Set.mem_iUnion₂.mp hw
    rcases mem_insert.mp hk with hki|hk
    · subst k
      exact .inl (oscEvent_mono (min_le_left _ _) _ _ _ hk')
    exact .inr (Set.mem_iUnion₂.mpr ⟨k,hk,oscEvent_mono (min_le_right _ _) _ _ _ hk'⟩)

variable {ρ : Plane → ℝ} {H : Cutoff ρ} {s : ℝ} {j J : ℕ}

theorem low_block (H : Cutoff ρ) (hs : 0 < s) (hr : 0 < r)
    {u : Spectrum} (hj : j < J)
    (he : ∀ k ∈ freqBox (2^J), ‖u k‖ ≤ r / ((freqBox (2^J)).card+1)) :
    blockSize ρ (-s) u j ≤ r := by
  let S := freqBox (2^J)
  let q := r/((S.card:ℝ)+1)
  have hq : 0 ≤ q := by unfold q; positivity
  have ht : freqBox (2^(j+1)) ⊆ S := freqBox_mono (Nat.pow_le_pow_right (by norm_num) hj)
  refine (mul_le_of_le_one_left (norm_nonneg _) (weight_nonpos (neg_nonpos.mpr hs.le) _)).trans ?_
  apply (ContinuousMap.norm_le _ hr.le).mpr
  intro x
  rw [block,trigSum_eval]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (show (∑ _k ∈ S, q) ≤ r from ?_)
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => hq))
    apply sum_le_sum
    intro k hk
    rw [norm_mul,charT_abs,mul_one,norm_mul,Complex.norm_real,norm_eq_abs,
      abs_of_nonneg (H.band_nonneg _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (H.band_le_one _ _)).trans (he k (ht hk))
  rw [sum_const,nsmul_eq_mul]
  unfold q
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

end Kawasaki
