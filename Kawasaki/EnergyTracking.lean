import Kawasaki.EnergyCrossing

/-! The terminal gap under approximate, bounded feedback. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Energy
open Comparison
variable {T t s r D R L B ε : ℝ} {b c : ℝ → Phase}
    {f u : ℕ → ℝ → Phase} {m n j : ℕ}
variable {δ M A : ℝ} {X : ℝ → Phase}

def miss (T δ : ℝ) (X b : ℝ → Phase) (t : ℝ) := -b t + gain T δ t • X t

theorem miss_lp (hδ : 0 < δ) (hx : Continuous X) (hb : MemLp b 2 (timeLaw T)) :
    MemLp (miss T δ X b) 2 (timeLaw T) :=
  hb.neg.add ((time_cont_lp ((gain_cont hδ T).smul hx).continuousOn T).mono_exponent (by norm_num))

theorem feedback_gap (hT : 0 < T) (hδ : 0 < δ) (hB : 0 < B) (hR : 0 < R)
    (hm : B*((D/T)^2+(1/δ)^2*(T*ε^2)) < R^2)
    (hx : Continuous X) (hb : MemLp b 2 (timeLaw T))
    (he : ∀ t ∈ Icc 0 T, tilt (gain T δ) t * ‖X t‖^2 ≤
      B * (D^2 + tilt (gain T δ) t * action t (miss T δ X b)))
    (hf : ∀ s ∈ Ioc 0 T, ‖b s - clip R (gain T δ s • X s)‖ ≤ ε) :
    ‖X T‖ < R * δ := by
  have hv : ∀ t ∈ Icc 0 T, ‖gain T δ t • X t‖ < R := by
    apply no_cross ((gain_cont hδ T).smul hx).norm
    intro t ht hh
    refine terminal_estimate hT hδ hB ht hR (action_nn _ _)
      (action_early ht (miss_lp hδ hx hb) ?_) hm (he t ht)
    intro s hs
    have hu := hf s ⟨hs.1,hs.2.le.trans ht.2⟩
    rw [clip_eq hR (hh s hs).le] at hu
    rw [miss,add_comm,← sub_eq_add_neg,norm_sub_rev]
    exact hu
  have hh := hv T (right_mem_Icc.mpr hT.le)
  rw [norm_smul,Real.norm_of_nonneg (gain_pos hδ _ _).le,gain_eq le_rfl,sub_self,
    zero_add,div_mul_eq_mul_div,one_mul] at hh
  exact (div_lt_iff₀ hδ).mp hh

theorem tracking {Y : ℕ → ℝ → Phase} (hT : 0 < T) (hδ : 0 < δ)
    (hB : 0 < B) (hR : 0 < R) (hmargin : B*(D/T)^2 < R^2)
    (hy : ∀ n, Continuous (Y n)) (hu : ∀ n, MemLp (u n) 2 (timeLaw T)) (hb : ∀ n t, ‖u n t‖ ≤ R)
    (hdelay : ∀ n t, t ∈ Ioc 0 T → ∃ r ∈ Icc 0 t, t-r ≤ 2*mesh n ∧
      ‖u n t - clip R (gain T δ r • Y n r)‖ ≤ 2*mesh n)
    (hs : ∀ n m t, t ∈ Icc 0 T → ‖Y n t - Y m t‖^2 ≤ B*action t (u n - u m))
    (he : ∀ n t, t ∈ Icc 0 T → tilt (gain T δ) t * ‖Y n t‖^2 ≤
      B * (D^2 + tilt (gain T δ) t * action t (miss T δ (Y n) (u n)))) :
    ∀ᶠ n in atTop, ‖Y n T‖ < R * δ := by
  let f (n : ℕ) (r : ℝ) := clip R (gain T δ r • Y n r)
  have hd : Delayed T ((2*(1/δ))^2*B) R u f := by
    refine ⟨by positivity,hb,hu,fun n => (clip_cont hR).comp
      ((gain_cont hδ T).smul (hy n)),hdelay,fun n m t ht => ?_⟩
    have hg := clip_lip hR (gain T δ t • Y n t) (gain T δ t • Y m t)
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (gain_pos hδ T t).le] at hg
    have hf : ‖f n t-f m t‖ ≤ (2*(1/δ))*‖Y n t-Y m t‖ := hg.trans (by
      rw [mul_assoc]; gcongr; exact gain_le hδ _ _)
    apply (pow_le_pow_left₀ (norm_nonneg _) hf 2).trans
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs n m t ht) (sq_nonneg _)
  obtain ⟨ε,hε,hm⟩ := margin δ hmargin
  exact (hd.error hε).mono fun n hn => feedback_gap hT hδ hB hR hm (hy n) (hu n) (he n) hn

end Kawasaki.Energy

