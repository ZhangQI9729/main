import Kawasaki.EnergyFeller

/-! Stationarity and reversibility of the realization in the affine energy space. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {σ : ℝ} {Q : Measure (Noise T)} {B : RealMode → ℝ → W → ℝ}
  {x y z : Phase} {w u : Noise T} {L : ℝ}
open scoped BoundedContinuousFunction

def position (Y : FieldVersions H W) (t : ℝ) (w : W) := loc (trace Y w t)

theorem position_adapted (Y : FieldVersions H W) (t : ℝ) :
    Measurable[Y.history t] (position Y t) :=
  (loc_cont H).measurable.comp (Y.adapted rough_pos t).measurable

theorem position_meas (Y : FieldVersions H W) (t : ℝ) : Measurable (position Y t) :=
  (position_adapted Y t).mono (Y.history.le t) le_rfl

theorem position_cont (Y : FieldVersions H W) (w : W) :
    Continuous (fun t => position Y t w) := (loc_cont H).comp (trace_cont Y w)

theorem position_initial (Y : FieldVersions H W) : position Y 0 = state ∘ Y.initial :=
  funext fun w => congrArg state (trace_coeff Y w le_rfl zero_lt_one)

theorem section_first (hs : 0 ≤ s) (ht : 0 ≤ T) (Y : FieldVersions H W) (w : W) :
    loc (extend ht (sectionAt hs T Y w) 0) = position Y s w := by
  rw [section_on hs ht Y w (left_mem_Icc.mpr ht),add_zero]; rfl

theorem section_pos (hs : 0 ≤ s) (ht : 0 ≤ T) (Y : FieldVersions H W) (w : W)
    (t : Window T) : viewPath (sectionAt hs T Y w) t = position Y (s+t) w := by
  change loc (sectionAt hs T Y w t) = _
  rw [← at_window ht,section_on hs ht Y w t.property]; rfl

theorem position_joint {g : ℝ → ℝ} (h : JointInvariant P (Y.field rough_pos) g) :
    JointInvariant P (position Y) g := by
  intro ι _ r hr hg
  let F (x : ι → Rough H) (i : ι) := loc (x i)
  have hm : Measurable F := measurable_pi_lambda _ fun i =>
    (loc_cont H).measurable.comp (measurable_pi_apply i)
  have he (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) :
      P.map (fun w i => position Y (z i) w) =
        (P.map (fun w i => Y.field rough_pos (z i) w)).map F := by
    rw [Measure.map_map hm (measurable_pi_lambda _ fun i => Y.measurable _ _)]
    exact congrArg (Measure.map · P) (funext fun w => funext fun i => by
      simp only [position,trace,Y.state_eq _ (hz i)]; rfl)
  rw [he r hr,he _ hg,h ι r hr hg]

theorem position_rev (h : StationarySolution P Y M a d ν A χ U V) :
    ReversibleLaw P (position Y) :=
  ⟨fun t _ => position_meas Y t,fun s hs => position_joint ((h.reversible _ rough_pos).shift s hs),
    fun t ht => position_joint ((h.reversible _ rough_pos).reverse t ht)⟩

theorem position_law {Φ : ProbabilityMeasure Spectrum} (hi : P.map Y.initial = Φ.toMeasure) :
    P.map (position Y 0) = Φ.toMeasure.map state := by
  have hm : Measurable Y.initial := (coeff_embedding H _).measurable.comp (Y.measurable zero_lt_one 0)
  rw [position_initial,← hi,Measure.map_map state_meas hm]

end Kawasaki.Energy

