import Kawasaki.CharacteristicStep

/-! Iterate the one-step formula along the partition. The multiplier
is allowed to be any bounded function of the original past. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
open Finset JumpSystem

theorem ratio_iteration (f : ℕ → ℂ) (g : ℕ → ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (n : ℕ) (he : ∀ i ∈ Finset.range n, ‖f (i+1) - z * f i‖ ≤ g i) :
    ‖f n - z^n * f 0‖ ≤ ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx := ih fun i hi => he i (mem_range.mpr (lt_trans (mem_range.mp hi) (Nat.lt_succ_self _)))
    rw [sum_range_succ,add_comm _ (g n),
      show f (n+1) - z^(n+1) * f 0 = (f (n+1) - z*f n) + z*(f n - z^n*f 0) by ring]
    exact (norm_add_le _ _).trans (add_le_add (he n (by simp)) (by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hx))

def waveCost (M : ℝ → W → ℝ) (u a b : ℝ) (n i : ℕ) (w : W) :=
  4*u^2 * charWeight u (meshInc M a b n i w) * (meshInc M a b n i w)^2

namespace LinearBracket
variable (h : LinearBracket P 𝓕 T M M c) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {G : W → ℂ} (hg : Measurable[𝓕 a] G) (hG : ∀ w, ‖G w‖ ≤ 1) (u : ℝ)
include h ha hab hb
include hg hG in
theorem wave_iterate (n : ℕ) (hz : ‖waveRatio u c (gap a b n)‖ ≤ 1) :
    ‖(∫ w, G w * charWave (u*inc M a b w) ∂P) -
      waveRatio u c (gap a b n)^(n+1) * (∫ w, G w ∂P)‖ ≤
      ∑ i ∈ Finset.range (n+1), ∫ w, waveCost M u a b n i w ∂P := by
  let F (t : ℝ) (w : W) := G w * charWave (u*inc M a t w)
  let f (i : ℕ) := ∫ w, F (node a b n i) w ∂P
  let g (i : ℕ) := ∫ w, waveCost M u a b n i w ∂P
  have he (i) (hi : i ∈ Finset.range (n+1)) :
      ‖f (i+1) - waveRatio u c (gap a b n) * f i‖ ≤ g i := by
    obtain ⟨hl,hm,hr⟩ := node_bounds hab hi
    have hx : Measurable[𝓕 (node a b n i)] (F (node a b n i)) :=
      (hg.mono (𝓕.mono hl) le_rfl).mul (charWave_cont.measurable.comp
        (measurable_const.mul (h.left.mart.inc_meas ha hl (hm.trans (hr.trans hb)))))
    have hx' (w) : ‖F (node a b n i) w‖ ≤ 1 := by
      simp only [F,norm_mul,norm_charWave,mul_one]; exact hG w
    have hy := h.wave_step (ha.trans hl) hm (hr.trans hb) hx hx' u
    have eq (w) : F (node a b n i) w * charWave (u * meshInc M a b n i w) =
        F (node a b n (i+1)) w := by
      unfold F meshInc inc
      rw [mul_assoc,← charWave_add]
      ring_nf
    rw [node_sub] at hy
    unfold f
    simp_rw [← eq]
    exact hy
  have hh := ratio_iteration f g hz (n+1) he
  have h0 : f 0 = ∫ w, G w ∂P := by simp [f,F,inc]
  rw [h0,show f (n+1) = ∫ w, F b w ∂P by simp only [f,node_final]] at hh
  exact hh

omit [IsProbabilityMeasure P] in
theorem waveCost_integrable (n : ℕ) (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
    Integrable (waveCost M u a b n i) P := by
  obtain ⟨hl,hm,hr⟩ := node_bounds hab hi
  have hd := (h.left.mart.inc_meas (ha.trans hl) hm (hr.trans hb)).mono (𝓕.le _) le_rfl
  have hC : Measurable (fun w => 4*u^2*charWeight u (meshInc M a b n i w)) :=
    measurable_const.mul (measurable_const.min
      (continuous_abs.measurable.comp (measurable_const.mul hd)))
  exact (h.left.inc_lp (ha.trans hl) hm (hr.trans hb)).integrable_sq.bdd_mul
    hC.aestronglyMeasurable (c := 4*u^2) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (charWeight_nonneg _ _))]
      exact mul_le_of_le_one_right (by positivity) (charWeight_le _ _))

end LinearBracket
end Kawasaki
