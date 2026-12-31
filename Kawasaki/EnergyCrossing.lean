import Kawasaki.EnergyGain

/-! A strict energy margin precludes a first crossing of the feedback bound. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Energy
open Comparison
variable {T t s r D R L B ε : ℝ} {b c : ℝ → Phase}
    {f u : ℕ → ℝ → Phase} {m n j : ℕ}
variable {δ M A : ℝ} {X : ℝ → Phase}

theorem no_cross {v : ℝ → ℝ} (hv : Continuous v)
    (h : ∀ t ∈ Icc 0 T, (∀ s ∈ Ioo 0 t, v s < R) → v t < R) :
    ∀ t ∈ Icc 0 T, v t < R := by
  intro t ht
  by_contra! ha
  have hc : IsCompact (Icc 0 T ∩ {s | R ≤ v s}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hv)
  obtain ⟨s,⟨hs,hb⟩,hm⟩ := hc.exists_isLeast ⟨t,ht,ha⟩
  apply (h s hs _).not_ge hb
  intro r hr
  exact lt_of_not_ge fun h' => hr.2.not_ge (hm ⟨⟨hr.1.le,hr.2.le.trans hs.2⟩,h'⟩)

theorem action_early (ht : t ∈ Icc 0 T) (hb : MemLp b 2 (timeLaw T))
    (hk : ∀ s ∈ Ioo 0 t, ‖b s‖ ≤ ε) : action t b ≤ T*ε^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_right ht.2 (sq_nonneg ε))
  rw [← time_const ht.1]
  apply integral_mono_ae (action_int (hb.mono_measure (time_le ht.2))) (integrable_const _)
  have hn : ∀ᵐ s ∂timeLaw t, s ≠ t := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_eq_eq_singleton] using (measure_singleton (μ := timeLaw t) t)
  filter_upwards [hn,ae_restrict_mem measurableSet_Ioc] with s hs hr
  exact pow_le_pow_left₀ (norm_nonneg _) (hk s ⟨hr.1,lt_of_le_of_ne hr.2 hs⟩) _

theorem margin (δ : ℝ) (h : B*(D/T)^2 < R^2) :
    ∃ ε : ℝ, 0 < ε ∧ B*((D/T)^2+(1/δ)^2*(T*ε^2)) < R^2 := by
  have hf : Continuous (fun ε : ℝ => B*((D/T)^2+(1/δ)^2*(T*ε^2))) := by fun_prop
  have he := ((hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually_lt_const
    (show B*((D/T)^2+(1/δ)^2*(T*0^2)) < R^2 by simpa)
  exact (Eventually.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin) he).exists

theorem terminal_estimate (hT : 0 < T) (hδ : 0 < δ) (hB : 0 < B)
    (ht : t ∈ Icc 0 T) (hR : 0 < R) (ha : 0 ≤ A) (hb : A ≤ T*ε^2)
    (hm : B*((D/T)^2+(1/δ)^2*(T*ε^2)) < R^2)
    (he : tilt (gain T δ) t * ‖X t‖^2 ≤ B * (D^2 + tilt (gain T δ) t * A)) :
    ‖gain T δ t • X t‖ < R := by
  have hc : 0 < T+δ := by positivity
  have hg := gain_pos hδ T t
  have hk := gain_le hδ T t
  rw [gain_tilt hδ ht] at he
  have hu : (gain T δ t)^2*‖X t‖^2 ≤ B*((D/(T+δ))^2+(gain T δ t)^2*A) := by
    rw [div_pow]
    field_simp
    linarith
  have hd : (D/(T+δ))^2 ≤ (D/T)^2 := by
    rw [div_pow,div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hT.le (by linarith) 2)
  have hl := mul_le_mul (pow_le_pow_left₀ hg.le hk 2) hb ha (sq_nonneg _)
  rw [norm_smul,Real.norm_of_nonneg hg.le]
  refine lt_of_not_ge fun hh => (not_lt_of_ge (pow_le_pow_left₀ hR.le hh 2)) ?_
  rw [mul_pow]
  exact hu.trans_lt ((mul_le_mul_of_nonneg_left (add_le_add hd hl) hB.le).trans_lt hm)

end Kawasaki.Energy

