import Kawasaki.CutPath
import Kawasaki.PathInvariance

/-! Extend a consistent countable family to all finite windows
and all negative exponents, with a single common sample space. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [MeasurableSpace W] {ρ : Plane → ℝ} {H : Cutoff ρ} {s r T : ℝ}

def horizon (i : ℕ) : ℝ := i+1
def loss (i : ℕ) := 1 / horizon i
theorem horizon_pos (i) : 0 < horizon i := by unfold horizon; positivity
theorem loss_pos (i) : 0 < loss i := one_div_pos.mpr (horizon_pos _)

theorem large_window (hs : 0 < s) (T : ℝ) : ∃ i, T < horizon i ∧ -s < -loss i := by
  obtain ⟨i,hi⟩ := exists_nat_gt (max T (1/s))
  have hh : max T (1/s) < horizon i := hi.trans (lt_add_one _)
  exact ⟨i,(max_lt_iff.mp hh).1,neg_lt_neg ((one_div_lt (horizon_pos _) hs).mpr
    (max_lt_iff.mp hh).2)⟩

abbrev DiagonalPath (H : Cutoff ρ) := ∀ i, DPath (horizon i) (Little H (-loss i))

structure FieldVersions (H : Cutoff ρ) (W : Type) [MeasurableSpace W] where
  diagonal : W → DiagonalPath H
  meas : ∀ i, Measurable (fun w => diagonal w i)
  cont : ∀ w i, Continuous (diagonal w i).val
  agrees : ∀ w i j (t : Window (horizon i)) (u : Window (horizon j)), (t:ℝ) = u →
    coeff H (-loss i) (diagonal w i t) = coeff H (-loss j) (diagonal w j u)

namespace FieldVersions
variable (Y : FieldVersions H W)

def field (hs : 0 < s) (t : ℝ) (w : W) : Little H (-s) :=
  if ht : 0 ≤ t then
    let i := (large_window hs t).choose
    let hi := (large_window hs t).choose_spec
    weaken H hi.2 (Y.diagonal w i ⟨t,ht,hi.1.le⟩)
  else 0

theorem coeff_field (hs : 0 < s) (w : W) (i : ℕ) (t : Window (horizon i)) :
    coeff H (-s) (Y.field hs t w) = coeff H (-loss i) (Y.diagonal w i t) := by
  simp only [field,dif_pos t.property.1,coeff_weaken]
  exact Y.agrees w _ _ _ _ rfl

theorem consistent (hs : 0 < s) (hr : 0 < r) (w : W) {t : ℝ} (ht : 0 ≤ t) :
    coeff H (-s) (Y.field hs t w) = coeff H (-r) (Y.field hr t w) := by
  obtain ⟨i,hi,_⟩ := large_window hs t
  exact (Y.coeff_field hs w i ⟨t,ht,hi.le⟩).trans (Y.coeff_field hr w i ⟨t,ht,hi.le⟩).symm

theorem field_eq (hs : 0 < s) (w : W) {i : ℕ} (hi : -s < -loss i) (t : Window (horizon i)) :
    Y.field hs t w = weaken H hi (Y.diagonal w i t) := by
  apply coeff_injective H _
  rw [coeff_weaken,Y.coeff_field hs w i t]

theorem measurable (hs : 0 < s) (t : ℝ) : Measurable (Y.field hs t) := by
  by_cases ht : 0 ≤ t
  · obtain ⟨i,hi,he⟩ := large_window hs t
    have h := (lipschitz_weaken H he).continuous.measurable.comp
      ((DPath.eval_measurable ⟨t,ht,hi.le⟩).comp (Y.meas i))
    rw [show Y.field hs t = fun w => weaken H he (Y.diagonal w i ⟨t,ht,hi.le⟩)
      from funext fun w => Y.field_eq hs w he ⟨t,ht,hi.le⟩]
    exact h
  change Measurable (fun w => Y.field hs t w)
  simp only [field,dif_neg ht]
  exact measurable_const

theorem continuous (hs : 0 < s) (w : W) :
    ContinuousOn (fun t => Y.field hs t w) (Ici 0) := by
  intro t ht
  obtain ⟨i,hi,he⟩ := large_window hs t
  have hc : ContinuousOn (fun t => Y.field hs t w) (Icc 0 (horizon i)) := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact ((lipschitz_weaken H he).continuous.comp (Y.cont w i)).congr
      (fun r => (Y.field_eq hs w he r).symm)
  exact (hc t ⟨ht,hi.le⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hi)))

end FieldVersions
end Kawasaki
