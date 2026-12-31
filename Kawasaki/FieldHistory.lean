import Kawasaki.LimitMoments

/-! Natural filtration, common to all regularity indices by the
measurable Fourier embedding. For convenience extend by X(0) before 0. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.FieldVersions
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {s r t : ℝ}
    {W : Type} [m : MeasurableSpace W] (Y : FieldVersions H W)

def state (hs : 0 < s) (t : ℝ) := Y.field hs (max 0 t)

theorem state_eq (hs : 0 < s) (ht : 0 ≤ t) : Y.state hs t = Y.field hs t := by
  rw [state,max_eq_right ht]

theorem state_cont (hs : 0 < s) (w : W) : Continuous (fun t => Y.state hs t w) :=
  (Y.continuous hs w).comp_continuous (continuous_const.max continuous_id) (fun u => show 0 ≤ max 0 u from le_max_left _ _)

theorem joint (hs : 0 < s) : Measurable (fun y : W × ℝ => Y.state hs y.2 y.1) :=
  (measurable_uncurry_of_continuous_of_measurable (u := Y.state hs) (Y.state_cont hs)
    (fun _ => Y.measurable hs _)).comp measurable_swap

theorem state_consistent (hs : 0 < s) (hr : 0 < r) (t : ℝ) :
    coeff H (-s) ∘ Y.state hs t = coeff H (-r) ∘ Y.state hr t :=
  funext fun w => Y.consistent hs hr w (le_max_left 0 t)

def historyAt (hs : 0 < s) : Filtration ℝ m :=
  Filtration.natural (Y.state hs) (fun _ => (Y.measurable hs _).stronglyMeasurable)

def history := Y.historyAt zero_lt_one

theorem adapted_at (hs : 0 < s) (hr : 0 < r) : StronglyAdapted (Y.historyAt hr) (Y.state hs) := by
  have h : StronglyAdapted (Y.historyAt hr) (Y.state hr) :=
    Filtration.stronglyAdapted_natural _
  intro t
  apply Measurable.stronglyMeasurable
  apply (coeff_embedding H (-s)).measurable_comp_iff.mp
  rw [Y.state_consistent hs hr t]
  exact (coeff_embedding H _).measurable.comp (h t).measurable

theorem history_le (hs : 0 < s) (hr : 0 < r) : Y.historyAt hs ≤ Y.historyAt hr := by
  intro t
  exact iSup₂_le fun u hu => measurable_iff_comap_le.mp
    (((Y.adapted_at hs hr) u).measurable.mono ((Y.historyAt hr).mono hu) le_rfl)

theorem same_history (hs : 0 < s) : Y.historyAt hs = Y.history :=
  le_antisymm (Y.history_le hs zero_lt_one) (Y.history_le zero_lt_one hs)

theorem adapted (hs : 0 < s) : StronglyAdapted Y.history (Y.state hs) :=
  Y.adapted_at hs zero_lt_one

theorem marginal {P : Measure W} {Y : FieldVersions H W} {hs : 0 < s}
    (h : ReversibleLaw P (Y.field hs)) (t : ℝ) :
    P.map (Y.state hs t) = P.map (Y.field hs 0) :=
  h.marginal _ (le_max_left 0 t)

end Kawasaki.FieldVersions
