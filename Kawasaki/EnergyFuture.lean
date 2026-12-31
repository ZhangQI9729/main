import Kawasaki.EnergySection

/-! Recover the fresh noise from the future path alone. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {B : RealMode → ℝ → W → ℝ} {q : RealMode → ℝ}

theorem obs_add {x f : ℝ → Rough H} (hs : 0 ≤ s) (ht : t ∈ Icc 0 T) (i : RealMode)
    (hi : Integrable (fun r => velocity ν A χ i (x r) (f r)) (timeLaw (s+T))) :
    obs ν A χ i (fun r => x (s+r)) (fun r => f (s+r)) t =
      obs ν A χ i x f (s+t) - obs ν A χ i x f s := by
  let g (r) := velocity ν A χ i (x r) (f r)
  have hh : IntervalIntegrable g volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr
      (hi.mono_measure (time_le (le_add_of_nonneg_right (ht.1.trans ht.2))))
  have hu : IntervalIntegrable g volume s (s+t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_add_of_nonneg_right ht.1)).mpr
      (hi.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hs (shift_mem hs ht).2) le_rfl))
  unfold obs
  rw [intervalIntegral.integral_comp_add_left g,add_zero,
    ← intervalIntegral.integral_add_adjacent_intervals hh hu]
  unfold g
  ring_nf

variable [IsProbabilityMeasure P]
theorem velocity_ae (ht : 0 ≤ T) (h : FieldSolution P Y M a d ν A χ U V) :
    ∀ᵐ w ∂P, ∀ i, Integrable (fun r => velocity ν A χ i (trace Y w r)
      (evaluation Y V w r)) (timeLaw T) := by
  obtain ⟨_,_,_,hr⟩ := ready_extract (on_window h.martingaleSolution ht) strictMono_id
  filter_upwards [hr] with w hw i
  have hi := hw.velocity_int ν A i
  by_cases hc : χ = 0
  · subst χ; simp only [linear_velocity] at hi ⊢; exact hi
  rw [cubeChoice,if_neg hc] at hi
  exact hi

theorem reads_future (hs : 0 ≤ s) (ht : 0 ≤ T) (h : StationarySolution P Y M a d ν A χ U V)
    (he : Prepared P Y (U ∘ Y.base) (V ∘ Y.base) T (wickScale a d ν) χ φ)
    (hb : DrivenBy P Y (V ∘ Y.base) ν A χ (s+T) B) :
    ∀ᵐ w ∂P, readNoise ht (wickScale a d ν) ν A χ φ (sectionAt hs T Y w) =
      noisePath ht (future s B) w := by
  have hh : ∀ᵐ w ∂P, χ ≠ 0 → values ht (wickScale a d ν) φ 3 (sectionAt hs T Y w) =ᵐ[timeLaw T]
      fun r => evaluation Y V w (s+r) := by
    by_cases hc : χ = 0
    · exact ae_of_all _ fun _ e => (e hc).elim
    exact (section_cube hs ht h he hc).mono fun _ hw _ => hw
  filter_upwards [hb,hh,velocity_ae (add_nonneg hs ht) h.toFieldSolution] with w hw hc hi
  apply congrArg (collectNoise ht)
  funext i t
  change obs _ _ _ _ _ _ _ = B i (s+t.val) w - B i s w
  rw [hw _ _ (shift_mem hs t.property),hw _ _ ⟨hs,le_add_of_nonneg_right ht⟩,
    ← obs_process,← obs_process]
  erw [← obs_add hs t.property i (hi i)]
  rw [obs,obs,section_on hs ht Y w t.property,section_on hs ht Y w (left_mem_Icc.mpr ht),
    intervalIntegral.integral_of_le t.property.1,intervalIntegral.integral_of_le t.property.1]
  congr 1
  apply integral_congr_ae
  by_cases hχ : χ = 0
  · subst χ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp only [linear_velocity,section_on hs ht Y w
      (Icc_subset_Icc_right t.property.2 (Ioc_subset_Icc_self hr))]
  filter_upwards [(hc hχ).filter_mono (ae_mono (time_le t.property.2)),
    ae_restrict_mem measurableSet_Ioc] with r hv hr
  rw [section_on hs ht Y w (Icc_subset_Icc_right t.property.2 (Ioc_subset_Icc_self hr)),hv]

end Kawasaki.Energy

