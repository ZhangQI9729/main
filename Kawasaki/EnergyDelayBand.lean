import Kawasaki.EnergyDelay

/-! Uniform control of the delay error using one fixed continuous comparison curve. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Energy
open Comparison
variable {T t s r D R L B ε : ℝ} {b c : ℝ → Phase}
    {f u : ℕ → ℝ → Phase} {m n j : ℕ}
namespace Delayed
variable (h : Delayed T D R u f)
include h

theorem initial : Band T D (1 + 2*R) u := by
  refine ⟨0,fun n _ m _ t ht => ?_⟩
  have he := (norm_sub_le _ _).trans (add_le_add (h.bound n t) (h.bound m t))
  have hr := (norm_nonneg _).trans (h.bound n t)
  exact le_trans (show ‖u n t-u m t‖ ≤ 1+2*R by linarith)
    (le_mul_of_one_le_right (by positivity) (scale_one h.pos ht.1.le))

theorem close (hB : 0 < B)
    (hu : ∀ t ∈ Ioc 0 T, ‖u n t - u m t‖ ≤ B*scaleAt D t) (ht : t ∈ Icc 0 T) :
    ‖f n t-f m t‖ ≤ B/8*scaleAt D t :=
  le_of_sq_le_sq ((h.stable n m t ht).trans
    (scale_action h.pos ht ((h.lp n).sub (h.lp m)) hu))
      (mul_nonneg (by positivity) (scale_pos _ _).le)

theorem compare (hB : 0 < B) (hu : Band T D B u) :
    ∃ j : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Ioc 0 T,
      ‖u n t-f j t‖ ≤ B/4*scaleAt D t ∧ ‖f n t-f j t‖ ≤ B/8*scaleAt D t := by
  obtain ⟨j,hj⟩ := hu
  have hf := isCompact_Icc.uniformContinuousOn_of_continuous
    ((h.cont j).continuousOn (s := Icc 0 T))
  obtain ⟨δ,hδ,hg⟩ := Metric.uniformContinuousOn_iff.mp hf (B/16) (by positivity)
  have he : Tendsto (fun n => 2*mesh n) atTop (𝓝 0) := by simpa using mesh_limit.const_mul 2
  refine ⟨j,?_⟩
  filter_upwards [eventually_ge_atTop j,he.eventually_lt_const hδ,
    he.eventually_lt_const (by positivity : 0 < B/16)] with n hn hd hb t ht
  have ha := h.close hB (hj n hn j le_rfl) (t := t) (Ioc_subset_Icc_self ht)
  refine ⟨?_,ha⟩
  obtain ⟨r,hr,hr',hu⟩ := h.delay n t ht
  have hv := h.close hB (hj n hn j le_rfl) (t := r) ⟨hr.1,hr.2.trans ht.2⟩
  have hs : dist r t < δ := by
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.2)]
    exact hr'.trans_lt hd
  have hw := hg r ⟨hr.1,hr.2.trans ht.2⟩ t (Ioc_subset_Icc_self ht) hs
  rw [dist_eq_norm] at hw
  have ha' := mul_le_mul_of_nonneg_left (scale_mono h.pos hr.2) hB.le
  have hb' := le_mul_of_one_le_right hB.le (scale_one h.pos ht.1.le)
  have tri (x y z : Phase) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  calc
    _ ≤ ‖u n t-f n r‖ + ‖f n r-f j r‖ + ‖f j r-f j t‖ :=
      (tri _ (f j r) _).trans (add_le_add (tri _ (f n r) _) le_rfl)
    _ ≤ _ := by linarith

end Delayed

end Kawasaki.Energy

