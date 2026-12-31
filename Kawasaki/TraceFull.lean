import Kawasaki.TraceSpace

/-! The observed continuous paths have full measure in the good
set. Equality of the selected Wick versions is needed only almost
everywhere in time for their integrated drifts. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
variable {W W' : Type} [m : MeasurableSpace W] [m' : MeasurableSpace W']
    {P : Measure W} {P' : Measure W'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Y : FieldVersions H W} {Y' : FieldVersions H W'} {U V U' V' : WickMap H}
    {T M d : ℝ} {φ : ℕ → ℕ} {r : ℕ}

variable (ht : 0 ≤ T)

theorem rough_pos : (0:ℝ) < 1/8 := by norm_num

def sample (T : ℝ) (Y : FieldVersions H W) : W → Paths H T :=
  windowPath (Y.field rough_pos) (Y.continuous rough_pos) id continuous_id (fun _ hr => hr.1)

theorem sample_on (Y : FieldVersions H W) (w : W) {r : ℝ} (hr : r ∈ Icc 0 T) :
    extend ht (sample T Y w) r = trace Y w r := by
  rw [trace,Y.state_eq _ hr.1]
  exact at_window ht (sample T Y w) ⟨r,hr⟩

variable {x : Paths H T} {y u₁ v₁ : ℝ → Rough H}

theorem realize (h : Regular T D φ y u₁ v₁)
    (he : ∀ r ∈ Icc 0 T, extend ht x r = y r) :
    values ht D φ 2 x =ᵐ[timeLaw T] u₁ ∧ values ht D φ 3 x =ᵐ[timeLaw T] v₁ := by
  have hh : ∀ᵐ r ∂timeLaw T, values ht D φ 2 x r = u₁ r ∧ values ht D φ 3 x r = v₁ r := by
    filter_upwards [h.point,ae_restrict_mem measurableSet_Ioc] with r hr hm
    simp only [values,selected,Function.comp_apply,he r (Ioc_subset_Icc_self hm)]
    exact ⟨hr.1.limUnder_eq,hr.2.limUnder_eq⟩
  exact ⟨hh.mono fun _ h => h.1,hh.mono fun _ h => h.2⟩

theorem mem_valid (h : Regular T D φ y u₁ v₁) (hm : FixedMass y T M)
    (he : ∀ r ∈ Icc 0 T, extend ht x r = y r) :
    x ∈ valid ht H M D φ := by
  obtain ⟨hu,hv⟩ := realize ht h he
  refine ⟨fun r hr => ?_,extend_cont ht _,h.square.ae_eq hu.symm,h.cube.ae_eq hv.symm,?_⟩
  · rw [he _ hr]; exact hm _ hr
  filter_upwards [hu,hv,h.point,ae_restrict_mem measurableSet_Ioc] with r h₁ h₂ h₃ h₄
  rw [he r (Ioc_subset_Icc_self h₄),h₁,h₂]
  exact h₃

theorem obs_on (h : Regular T D φ y u₁ v₁)
    (he : ∀ r ∈ Icc 0 T, extend ht x r = y r) (ν A χ : ℝ) (i : RealMode) (hs : s ∈ Icc 0 T) :
    obs ν A χ i (extend ht x) (values ht D φ 3 x) s = obs ν A χ i y v₁ s := by
  rw [obs,obs,he s hs,he 0 (left_mem_Icc.mpr ht),intervalIntegral.integral_of_le hs.1,
    intervalIntegral.integral_of_le hs.1]
  apply congrArg (mode i (y s) - mode i (y 0) - ·)
  apply integral_congr_ae
  have hh : timeLaw s ≤ timeLaw T := Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl
  filter_upwards [((realize ht h he).2).filter_mono (ae_mono hh),
    ae_restrict_mem measurableSet_Ioc] with r hr hu
  rw [he r (Icc_subset_Icc_right hs.2 (Ioc_subset_Icc_self hu)),hr]

variable [MeasurableSpace (Paths H T)] [BorelSpace (Paths H T)]

include ht in
theorem sample_meas (Y : FieldVersions H W) : Measurable (sample T Y) := by
  obtain ⟨d,hd⟩ := window_embedding (E := Rough H) ht
  exact hd.measurable_comp_iff.mp
    (measurable_pi_lambda _ fun i => Y.measurable rough_pos (d i))

omit [IsProbabilityMeasure P] in
theorem valid_full (h : FieldSolution P Y M a d ν A χ U V) (hc : χ ≠ 0)
    (he : Converges P Y U V T (wickScale a d ν) φ) :
    ∀ᵐ x ∂P.map (sample T Y), x ∈ valid ht H M (wickScale a d ν) φ := by
  apply (ae_map_iff (sample_meas ht Y).aemeasurable (valid_meas ht M _ _)).mpr
  filter_upwards [trace_regular h hc ht he,trace_mass h T] with w hw hm
  exact mem_valid ht hw hm (fun _ hr => sample_on ht _ _ hr)

end Kawasaki.Comparison

