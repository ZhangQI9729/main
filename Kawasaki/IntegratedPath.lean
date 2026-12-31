import Kawasaki.UniformVersion

/-! Integral functionals on observed chains and the limiting field. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {E : Type} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {T t : ℝ}

def integrated (Y : ℝ → W → E) (b : E → ℝ) (t : ℝ) (w : W) :=
  ∫ r in (0:ℝ)..t, b (Y r w)

omit [MeasurableSpace W] [MeasurableSpace E] [BorelSpace E] [MetricSpace E] in
@[simp] theorem integrated_start (Y : ℝ → W → E) (b : E → ℝ) : integrated Y b 0 = 0 := by
  funext w
  simp [integrated]

theorem JumpSystem.Chain.window_integral {S B : Type} [Fintype S] [Fintype B]
    {J : JumpSystem S B} {ℓ : J.Schedule} {P : Measure W} {U : ℝ → W → S} (h : Chain ℓ P U)
    {G : Type} [NormedAddCommGroup G] (F : S → G) (b : G → ℝ)
    (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (w : W) :
    DPath.timeIntegral hT b t (h.window T F w) = occupation U (b ∘ F) 0 t w := by
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  change b (F (U (clipTime T r) w)) = b (F (U r w))
  rw [clipTime_eq (show r ∈ Icc 0 T from ⟨hr.1,hr.2.trans ht.2⟩)]

variable {Y : ℝ → W → E}

omit [MeasurableSpace W] [MeasurableSpace E] [BorelSpace E] in
theorem continuousWindow_integral (hc : ∀ w, ContinuousOn (fun r => Y r w) (Ici 0)) (b : E → ℝ)
    (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (w : W) :
    DPath.timeIntegral hT b t (continuousWindow Y hc T w) = integrated Y b t w := by
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  change b (Y (clipTime T r) w) = b (Y r w)
  rw [clipTime_eq (show r ∈ Icc 0 T from ⟨hr.1,hr.2.trans ht.2⟩)]

variable [SecondCountableTopology E] [CompleteSpace E]
    (hm : ∀ t, Measurable (Y t)) (hc : ∀ w, ContinuousOn (fun r => Y r w) (Ici 0))

theorem continuousWindow_adapted (ht : 0 ≤ t) :
    Measurable[naturalPast hm t] (continuousWindow Y hc t) := by
  letI : MeasurableSpace C(Window t,E) := borel _
  letI : BorelSpace C(Window t,E) := ⟨rfl⟩
  obtain ⟨d,hd⟩ := window_embedding (E := E) ht
  have ha : StronglyAdapted (naturalPast hm) Y := Filtration.stronglyAdapted_natural _
  have hmi (i) : Measurable[naturalPast hm t] (Y (d i)) :=
    (ha (d i)).measurable.mono ((naturalPast hm).mono (d i).property.2) le_rfl
  letI : MeasurableSpace W := naturalPast hm t
  have hu : Measurable (windowPath Y hc id continuous_id (T := t) (fun _ h => h.1)) :=
    hd.measurable_comp_iff.mp (measurable_pi_lambda _ hmi)
  exact DPath.continuous_ofContinuous.measurable.comp hu

include hc in
theorem integrated_adapted {b : E → ℝ} (hb : Measurable b) (ht : 0 ≤ t) :
    Measurable[naturalPast hm t] (integrated Y b t) := by
  have he : integrated Y b t = (DPath.timeIntegral ht b t) ∘ continuousWindow Y hc t :=
    funext fun w => (continuousWindow_integral hc b ht ⟨ht,le_rfl⟩ w).symm
  rw [he]
  exact (DPath.measurable_integral ht hb ht).comp (continuousWindow_adapted hm hc ht)

include hc in
omit [MeasurableSpace W] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] in
theorem integrated_cont {b : E → ℝ} (hb : Continuous b) (hT : 0 ≤ T) (w : W) :
    ContinuousOn (fun r => integrated Y b r w) (Icc 0 T) := by
  rw [← uIcc_of_le hT]
  unfold integrated
  apply intervalIntegral.continuousOn_primitive_interval
  rw [uIcc_of_le hT]
  exact ((hb.comp_continuousOn (hc w)).mono Icc_subset_Ici_self).integrableOn_Icc

end Kawasaki
