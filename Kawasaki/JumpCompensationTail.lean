import Kawasaki.PastJumps

/-! Finite expected compensator on the half-line implies a pathwise bound for the entire increasing jump sum. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I}
    {a b t T C : ℝ} {w : Ω}
namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)

variable [IsProbabilityMeasure μ] [Nonempty S]

theorem ae_bdd_jumping (hm : ∀ a, PredictableMark h.past a F)
    (hb : MarkBound F C) (hn : ∀ t w i, 0 ≤ F t w i) (hr : ∀ a, ℓ.Runs a)
    {V : Ω → ℝ} (hi : Integrable V μ)
    (he : ∀ a ≤ T, ∀ w, J.compensating X label F a T w ≤ V w) :
    ∀ᵐ w ∂μ, BddAbove (Set.range fun a => h.jumping label F a T w) := by
  let a (n : ℕ) := T - n
  let U (n : ℕ) := h.jumping label F (a n) T
  have ha (n) : a n ≤ T := sub_le_self _ (Nat.cast_nonneg _)
  have ho (n) : Measurable (U n) :=
    (h.mark_adapted label (hm (a n)) hb.envelope le_rfl (hr _) (ha n)).1.mono (h.past.le _) le_rfl
  have hp (n w) : 0 ≤ U n w := sum_nonneg fun _ _ => hn _ _ _
  let X' (n : ℕ) (w) := ENNReal.ofReal (U n w)
  have hs : Monotone X' := by
    intro i j hij w
    exact ENNReal.ofReal_le_ofReal (h.jumping_antitone label (fun s p => hn s w p) T
      (sub_le_sub_left (Nat.cast_le.mpr hij) _))
  have hv : (∫⁻ w, ⨆ n, X' n w ∂μ) ≤ ENNReal.ofReal (∫ w, V w ∂μ) := by
    rw [lintegral_iSup (fun n => (ho n).ennreal_ofReal) hs]
    apply iSup_le
    intro n
    obtain ⟨hu,hv,hc⟩ := h.mark_compensation label (hm (a n)) hb.envelope le_rfl (hr _) (ha n)
    rw [← ofReal_integral_eq_lintegral_ofReal (f := U n) hu (ae_of_all _ (hp n))]
    exact ENNReal.ofReal_le_ofReal (hc.trans_le (integral_mono hv hi (he (a n) (ha n))))
  filter_upwards [ae_lt_top (Measurable.iSup fun n => (ho n).ennreal_ofReal)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv)] with w hw
  refine ⟨(⨆ n, X' n w).toReal,?_⟩
  rintro _ ⟨s,rfl⟩
  obtain ⟨n,hn'⟩ := exists_nat_gt (T-s)
  have ha' : a n ≤ s := by unfold a; linarith
  apply (h.jumping_antitone label (fun t i => hn t w i) T ha').trans
  exact (ENNReal.ofReal_le_iff_le_toReal hw.ne).mp (le_iSup (fun n => X' n w) n)

end Kawasaki.JumpSystem.Chain

