import Kawasaki.Markov
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-! Joint measurability, including the past σ-field for the process
stopped at a deterministic time. Time discretizations approach from above. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Kawasaki.JumpSystem

def roundTime (n : ℕ) (t : ℝ) : ℝ := ⌈t*((n:ℝ)+1)⌉ / ((n:ℝ)+1)

theorem roundTime_ge (n : ℕ) (t : ℝ) : t ≤ roundTime n t :=
  (le_div_iff₀ (by positivity : (0:ℝ)<n+1)).mpr (Int.le_ceil _)

theorem roundTime_lt {t u : ℝ} (hu : t < u) : ∀ᶠ n in atTop, roundTime n t < u := by
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds (sub_pos.mpr hu))] with n hn
  have x := (div_lt_iff₀ (by positivity : (0:ℝ)<n+1)).mp hn
  exact (div_lt_iff₀ (by positivity : (0:ℝ)<n+1)).mpr
    ((Int.ceil_lt_add_one _).trans (by linarith))

variable {S B Ω : Type}

theorem StepPath.clip {w : ℝ → S} (h : StepPath w) (s t : ℝ) :
    ∃ u > t, ∀ r, t ≤ r → r < u → w (min r s) = w (min t s) := by
  rcases le_or_gt s t with hs|hs
  · refine ⟨t+1,by linarith,fun r hr _ => ?_⟩
    rw [min_eq_right (hs.trans hr),min_eq_right hs]
  · obtain ⟨u,hu,he⟩ := h.1 t
    exact ⟨u,hu,fun r hr hr' => by
      rw [min_eq_left hs.le]
      exact he _ (le_min hr hs.le) ((min_le_left _ _).trans_lt hr')⟩

theorem jointly_measurable {m : MeasurableSpace Ω} {Y : ℝ → Ω → S} (f : S → ℝ)
    (hm : ∀ t, Measurable (fun w => f (Y t w)))
    (hr : ∀ w t, ∃ u > t, ∀ r, t ≤ r → r < u → Y r w = Y t w) :
    Measurable (fun p : Ω × ℝ => f (Y p.2 p.1)) := by
  let F (n : ℕ) (p : Ω × ℝ) := f (Y (roundTime n p.2) p.1)
  have hF (n : ℕ) : Measurable (F n) := by
    have hg : Measurable (fun p : Ω × ℤ => f (Y ((p.2:ℝ)/((n:ℝ)+1)) p.1)) :=
      measurable_from_prod_countable_left fun i => hm ((i:ℝ)/((n:ℝ)+1))
    exact hg.comp (measurable_fst.prodMk (measurable_snd.mul_const ((n:ℝ)+1)).ceil)
  apply measurable_of_tendsto_metrizable hF
  rw [tendsto_pi_nhds]
  rintro ⟨w,t⟩
  obtain ⟨u,hu,he⟩ := hr w t
  apply tendsto_nhds_of_eventually_eq
  exact (roundTime_lt hu).mono fun n hn => congrArg f (he _ (roundTime_ge n _) hn)

variable [Fintype S] [Fintype B] {J : JumpSystem S B} {ℓ : J.Schedule}
    {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S} (h : Chain ℓ μ X)
namespace Chain

def past := h.toRawChain.past

include h in
theorem joint (f : S → ℝ) : Measurable (fun p : Ω × ℝ => f (X p.2 p.1)) :=
  jointly_measurable f (fun t => h.measurable_eval t f) (fun w => (h.regular w).1)

theorem progressive (t : ℝ) (f : S → ℝ) :
    Measurable[(h.past t).prod inferInstance] (fun p : Ω × ℝ => f (X (min p.2 t) p.1)) :=
  jointly_measurable (m := h.past t) (Y := fun r => X (min r t)) f
    (fun r => h.adapted_eval (min_le_right r t) f) (fun w => (h.regular w).clip t)

include h in
theorem time_measurable (w : Ω) (f : S → ℝ) : Measurable (fun t => f (X t w)) :=
  (h.joint f).comp (measurable_const.prodMk measurable_id)

end Chain
end Kawasaki.JumpSystem
