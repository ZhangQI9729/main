import Kawasaki.WickPathLimit

/-! e:wickshift for random paths in C(I,𝒞^{-a}). The same null set covers every time in I. -/
open MeasureTheory Filter Finset
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki
namespace Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a γ s t C D : ℝ}
    {u z : Spectrum} {f g : C(Torus,ℂ)} {m J : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
variable {I : Type*} [TopologicalSpace I] [CompactSpace I]

theorem wickshift_path (H : Cutoff ρ) (ha : 0 < a) (hγ : a < γ)
    {v : Ω → C(I,Little H γ)} {Z : Ω → C(I,Spectrum)} (hv : AEStronglyMeasurable v P)
    (hz : AEStronglyMeasurable Z P) (hr : ∀ᵐ x ∂P, ∀ t,
      RealSpectrum (coeff H γ (v x t)) ∧ RealSpectrum (Z x t))
    {W : ℕ → Ω → C(I,Little H (-a))}
    (h0 : ∀ᵐ x ∂P, ∀ t, coeff H (-a) (W 0 x t) = fourierT 1)
    (hw : ∀ i, 1 ≤ i → i ≤ m → TendstoInMeasure P
      (fun J x => pathPower H (-a) D i false J (Z x)) atTop (W i)) :
    TendstoInMeasure P (fun J x => pathPower H (-a) D m false J (modePath H γ (v x) + Z x))
      atTop (fun x => pathTranslate H (mixed_rule ha hγ).choose_spec m (v x) (fun i => W i x)) := by
  have hu : ∀ i, i ≤ m → TendstoInMeasure P
      (fun J x => pathPower H (-a) D i false J (Z x)) atTop (W i) := by
    intro i hi
    by_cases hj : 1 ≤ i
    · exact hw i hj hi
    have : i = 0 := by omega
    subst i
    apply tendstoInMeasure_of_tendsto_ae (fun _ =>
      (pathPower_cont H _ _ _ _ _).comp_aestronglyMeasurable hz)
    filter_upwards [h0] with x hx
    refine tendsto_const_nhds.congr fun J => ContinuousMap.ext fun t => ?_
    apply coeff_injective H (-a)
    change _ = coeff H (-a) (Chaos.power H (-a) D 0 false J (Z x t))
    rw [constant_power,constant_coeff,hx]
  have hf : Continuous (modePath (I := I) H γ) :=
    ContinuousMap.continuous_postcomp ⟨_,continuous_pi (coeff_cont H γ)⟩
  have hM := (hf.comp_aestronglyMeasurable hv).add hz
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun J =>
    (pathPower_cont H _ _ _ _ J).comp_aestronglyMeasurable hM)).mpr
  intro φ hφ
  obtain ⟨ψ,hψ,ht⟩ := joint_sequence hu hφ
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [hr,ht] with x hx hx'
  exact translate_path_limit H _ hx (hφ.comp hψ).tendsto_atTop hx'

end Wick

end Kawasaki

