import Kawasaki.EnergyFresh

/-! Shift a stationary window, including the chosen Wick cube and the good set. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}

def sectionAt (hs : 0 ≤ s) (T : ℝ) (Y : FieldVersions H W) : W → Paths H T :=
  windowPath (Y.field rough_pos) (Y.continuous rough_pos) (fun r => s+r)
    (continuous_const.add continuous_id) (fun _ hr => add_nonneg hs hr.1)

theorem section_meas (hs : 0 ≤ s) (ht : 0 ≤ T) (Y : FieldVersions H W) :
    Measurable (sectionAt hs T Y) := by
  obtain ⟨d,hd⟩ := window_embedding (E := Rough H) ht
  exact hd.measurable_comp_iff.mp (measurable_pi_lambda _ fun i => Y.measurable rough_pos (s+d i))

theorem section_on (hs : 0 ≤ s) (ht : 0 ≤ T) (Y : FieldVersions H W) (w : W)
    {r : ℝ} (hr : r ∈ Icc 0 T) : extend ht (sectionAt hs T Y w) r = trace Y w (s+r) := by
  rw [trace,Y.state_eq _ (add_nonneg hs hr.1)]
  exact at_window ht (sectionAt hs T Y w) ⟨r,hr⟩

variable [IsProbabilityMeasure P]
theorem section_law (hs : 0 ≤ s) (ht : 0 ≤ T) (h : StationarySolution P Y M a d ν A χ U V) :
    P.map (sample T Y) = P.map (sectionAt hs T Y) :=
  JointInvariant.path ht (h.reversible _ rough_pos).meas (Y.continuous _)
    (continuous_const.add continuous_id) (fun _ hr => add_nonneg hs hr.1)
    ((h.reversible _ rough_pos).shift s hs)

theorem section_ae (hs : 0 ≤ s) (ht : 0 ≤ T) (h : StationarySolution P Y M a d ν A χ U V)
    {p : Paths H T → Prop} (hp : MeasurableSet {x | p x}) (he : ∀ᵐ w ∂P, p (sample T Y w)) :
    ∀ᵐ w ∂P, p (sectionAt hs T Y w) := by
  have hu := (ae_map_iff (sample_meas ht Y).aemeasurable hp).mpr he
  rw [section_law hs ht h] at hu
  exact ae_of_ae_map (section_meas hs ht Y).aemeasurable hu

theorem section_cube (hs : 0 ≤ s) (ht : 0 ≤ T) (h : StationarySolution P Y M a d ν A χ U V)
    (he : Prepared P Y (U ∘ Y.base) (V ∘ Y.base) T (wickScale a d ν) χ φ) (hc : χ ≠ 0) :
    ∀ᵐ w ∂P, values ht (wickScale a d ν) φ 3 (sectionAt hs T Y w) =ᵐ[timeLaw T]
      fun r => evaluation Y V w (s+r) := by
  let D := wickScale a d ν
  let p (x : Paths H T) := values ht D φ 3 x =ᵐ[timeLaw T] fun t => V (lower H (extend ht x t))
  have hm : MeasurableSet {x | p x} := by
    apply ae_set (τ := timeLaw T) (p := fun z : Paths H T × ℝ =>
      values ht D φ 3 z.1 z.2 = V (lower H (extend ht z.1 z.2)))
    exact measurableSet_eq_fun (values_joint _ _ _ _)
      ((h.wick hc).2.1.comp ((lower_cont H).measurable.comp (extend_joint ht)))
  have hp : ∀ᵐ w ∂P, p (sample T Y w) := by
    filter_upwards [he hc] with w hw
    refine (realize ht hw (fun _ hr => sample_on ht Y w hr)).2.trans ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [sample_on ht _ _ (Ioc_subset_Icc_self hr),lower_trace]; rfl
  filter_upwards [section_ae hs ht h hm hp] with w hw
  refine EventuallyEq.trans (show values ht D φ 3 (sectionAt hs T Y w) =ᵐ[timeLaw T]
    fun t => V (lower H (extend ht (sectionAt hs T Y w) t)) from hw) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [section_on hs ht _ _ (Ioc_subset_Icc_self hr),lower_trace]; rfl

end Kawasaki.Energy

