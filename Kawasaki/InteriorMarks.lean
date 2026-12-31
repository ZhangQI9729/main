import Kawasaki.ControlledMetric
import Mathlib.Analysis.SpecificLimits.Basic

/-! A finite list of distinct interior cuts can be displaced by a small perturbation of the identity. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T r s : ℝ} {E : Type} [MetricSpace E]
variable {ι : Type} [Fintype ι] {u v : ι → Window T} {d : ℝ}

def Interior (u : ι → Window T) := Function.Injective u ∧ ∀ i, (u i : ℝ) ∈ Ioo 0 T

def Spaced (u : ι → Window T) (d : ℝ) :=
  (∀ i, (u i : ℝ) ∈ Icc d (T-d)) ∧ ∀ i j, i ≠ j → d ≤ dist (u i) (u j)

theorem Interior.spaced (h : Interior u) : ∃ d, 0 < d ∧ Spaced u d := by
  have h₁ : ∀ᶠ d in 𝓝 (0:ℝ), ∀ i, (u i : ℝ) ∈ Icc d (T-d) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [ge_mem_nhds (h.2 i).1,ge_mem_nhds (sub_pos.mpr (h.2 i).2)] with d hd hd'
    exact ⟨hd,by linarith⟩
  have h₂ : ∀ᶠ d in 𝓝 (0:ℝ), ∀ i j, i ≠ j → d ≤ dist (u i) (u j) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    filter_upwards [ge_mem_nhds (dist_pos.mpr (h.1.ne he))] with _ hd _
    exact hd
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  exact (he.and ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists

def marks (u : ι → Window T) (i : ι) : ℝ := u i

theorem shift_estimate (hd : 0 < d) (u v : ι → ℝ) (x y : ℝ) :
    |shiftTime d u v x - shiftTime d u v y| ≤ moveCost u v / d * |x-y| := by
  rw [shiftTime,shiftTime,← Finset.sum_sub_distrib,div_mul_eq_mul_div,mul_div_assoc,
    moveCost,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (tent_lip hd _ _ _) (abs_nonneg _)

theorem Spaced.slide (hd : 0 < d) (hs : Spaced u d)
    (hm : moveCost (marks u) (marks v) < d) :
    ∃ e : Window T ≃o Window T,
      (∀ t, (e t : ℝ) = (t:ℝ) + shiftTime d (marks u) (marks v) t) ∧ ∀ i, e (u i) = v i := by
  let f (t : ℝ) := t + shiftTime d (marks u) (marks v) t
  have hf : Continuous f := by unfold f shiftTime tent; fun_prop
  have hz (t : ℝ) (he : ∀ i, d ≤ |t-marks u i|) : f t = t := by
    have hh : shiftTime d (marks u) (marks v) t = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [tent_zero hd (he i),mul_zero]
    exact (congrArg (t+·) hh).trans (add_zero _)
  have h0 : f 0 = 0 := hz 0 fun i => by
    rw [zero_sub,abs_neg]
    exact (hs.1 i).1.trans (le_abs_self _)
  have ht : f T = T := hz T fun i =>
    (show d ≤ T-(u i:ℝ) by linarith [(hs.1 i).2]).trans (le_abs_self _)
  obtain ⟨e,he⟩ := interval_iso (shifted_mono hd hm) hf h0 ht
  refine ⟨e,he,fun i => Subtype.ext ?_⟩
  rw [he,shiftTime,Finset.sum_eq_single i]
  · simp [tent,marks]
  · intro j _ hj
    unfold marks
    rw [tent_zero hd (hs.2 i j (Ne.symm hj)),mul_zero]
  · simp

end Kawasaki.DPath

