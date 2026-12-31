import Kawasaki.EnergyDelayBand

/-! The feedback error tends to zero uniformly on the whole interval. -/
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

theorem half (hB : 0 < B) (hu : Band T D B u) : Band T D (B/2) u := by
  obtain ⟨j,hj⟩ := h.compare hB hu
  obtain ⟨n,hn⟩ := eventually_atTop.mp hj
  refine ⟨n,fun i hi m hm t ht => ?_⟩
  have hh := dist_triangle_right (u i t) (u m t) (f j t)
  simp only [dist_eq_norm] at hh
  linarith [(hn i hi t ht).1,(hn m hm t ht).1]

theorem iterate (n : ℕ) : Band T D ((1+2*R)*(1/2)^n) u := by
  have hr := (norm_nonneg _).trans (h.bound 0 0)
  induction n with
  | zero => simpa using h.initial
  | succ n ih =>
    rw [pow_succ,← mul_assoc,← div_eq_mul_one_div]
    exact h.half (by positivity) ih

theorem error (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioc 0 T, ‖u n t-f n t‖ ≤ ε := by
  have hr := (norm_nonneg _).trans (h.bound 0 0)
  have ha := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (1+2*R)).mul_const (scaleAt D T)
  rw [mul_zero,zero_mul] at ha
  obtain ⟨n,hn⟩ := (ha.eventually_lt_const hε).exists
  let B := (1+2*R)*(1/2:ℝ)^n
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨j,hj⟩ := h.compare hb (h.iterate n)
  filter_upwards [hj] with m hm t ht
  have hh := dist_triangle_right (u m t) (f m t) (f j t)
  simp only [dist_eq_norm] at hh
  have he : B * scaleAt D t ≤ ε :=
    (mul_le_mul_of_nonneg_left (scale_mono h.pos ht.2) hb.le).trans hn.le
  linarith [(hm t ht).1,(hm t ht).2]

end Delayed

end Kawasaki.Energy

