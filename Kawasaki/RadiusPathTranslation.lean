import Kawasaki.RadiusTranslation

/-! Real cutoff translation uniformly over the entire time interval. -/
open MeasureTheory Filter Finset
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a γ s t C D R : ℝ}
    {u z : Spectrum} {m : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
variable {I : Type*} [TopologicalSpace I] [CompactSpace I]
def smoothPathAt (H : Cutoff ρ) (s : ℝ) (J : ℝ) (x : C(I,Little H s)) : C(I,Little H s) :=
  ContinuousMap.comp ⟨_,smooth_cont H s J⟩ (modePath H s x)

theorem smooth_path_real (x : C(I,Little H γ)) :
    Tendsto (fun J : ℝ => smoothPathAt H γ J x) atTop (𝓝 x) := by
  have hu := (compact_smooth H (isCompact_range x.continuous)).comp x
  rw [Set.preimage_range,tendstoUniformlyOn_univ] at hu
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mpr hu

omit [CompactSpace I] in
theorem shift_path_real (H : Cutoff ρ) (r : ProductRule γ s C) (D : ℝ) (m : ℕ)
    {v : C(I,Little H γ)} {Z : C(I,Spectrum)}
    (hr : ∀ t, RealSpectrum (coeff H γ (v t)) ∧ RealSpectrum (Z t)) (hJ : (0:ℝ) < R) :
    pathPowerAt H s D m false R (modePath H γ v + Z) =
      pathTranslate H r m (smoothPathAt H γ R v) (fun i => pathPowerAt H s D i false R Z) := by
  apply ContinuousMap.ext
  intro t
  rw [pathTranslate_apply]
  exact shift_at H r D m (hr t).1 (hr t).2 hJ

theorem translate_path_real (H : Cutoff ρ) (r : ProductRule γ s C)
    {v : C(I,Little H γ)} {Z : C(I,Spectrum)} {W : ℕ → C(I,Little H s)}
    (hr : ∀ t, RealSpectrum (coeff H γ (v t)) ∧ RealSpectrum (Z t))
    {φ : ℕ → ℝ} (hφ : Tendsto φ atTop atTop)
    (hw : ∀ i, i ≤ m →
      Tendsto (fun n => pathPowerAt H s D i false (φ n) Z) atTop (𝓝 (W i))) :
    Tendsto (fun n => pathPowerAt H s D m false (φ n) (modePath H γ v + Z)) atTop
      (𝓝 (pathTranslate H r m v W)) := by
  have ht : Tendsto (fun n => pathTranslate H r m (smoothPathAt H γ (φ n) v)
      (fun i => pathPowerAt H s D i false (φ n) Z)) atTop (𝓝 (pathTranslate H r m v W)) := by
    unfold pathTranslate
    apply tendsto_finset_sum
    intro i hi
    have he := ((smooth_path_real v).comp hφ).prodMk_nhds
      (hw i (Nat.le_of_lt_succ (mem_range.mp hi)))
    exact (((factorPath_cont H r (m-i)).tendsto _).comp he).const_smul (m.choose i)
  refine ht.congr' ?_
  filter_upwards [hφ.eventually (eventually_gt_atTop 0)] with n hn
  exact (shift_path_real H r D m hr hn).symm

theorem wickshift_path_real (H : Cutoff ρ) (ha : 0 < a) (hγ : a < γ)
    {v : Ω → C(I,Little H γ)} {Z : Ω → C(I,Spectrum)} (hv : AEStronglyMeasurable v P)
    (hz : AEStronglyMeasurable Z P) (hr : ∀ᵐ x ∂P, ∀ t,
      RealSpectrum (coeff H γ (v x t)) ∧ RealSpectrum (Z x t))
    {W : ℕ → Ω → C(I,Little H (-a))}
    (h0 : ∀ᵐ x ∂P, ∀ t, coeff H (-a) (W 0 x t) = fourierT 1)
    (hw : ∀ i, 1 ≤ i → i ≤ m → TendstoInMeasure P
      (fun J x => pathPowerAt H (-a) D i false J (Z x)) atTop (W i)) :
    TendstoInMeasure P (fun J x => pathPowerAt H (-a) D m false J (modePath H γ (v x) + Z x))
      atTop (fun x => pathTranslate H (mixed_rule ha hγ).choose_spec m (v x) (fun i => W i x)) := by
  have hu : ∀ i, i ≤ m → TendstoInMeasure P
      (fun J x => pathPowerAt H (-a) D i false J (Z x)) atTop (W i) := by
    intro i hi
    by_cases hj : 1 ≤ i
    · exact hw i hj hi
    have : i = 0 := by omega
    subst i
    apply measure_of_ae_same
    intro J
    filter_upwards [h0] with x hx
    refine ContinuousMap.ext fun t => ?_
    apply coeff_injective H (-a)
    change _ = coeff H (-a) (Chaos.powerAt H (-a) D 0 false J (Z x t))
    rw [powerAt_zero,hx]
  have hf : Continuous (modePath (I := I) H γ) :=
    ContinuousMap.continuous_postcomp ⟨_,continuous_pi (coeff_cont H γ)⟩
  have hM := (hf.comp_aestronglyMeasurable hv).add hz
  apply radial_sequence hu (fun R =>
    (pathPowerAt_cont H _ _ _ _ R).comp_aestronglyMeasurable hM)
  intro r hr'
  filter_upwards [hr] with x hx
  exact fun hw' => translate_path_real H _ hx hr' hw'

end Kawasaki.Wick

