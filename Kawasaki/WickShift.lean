import Kawasaki.WickJointSequence

/-! e:wickshift for arbitrary real random distributions and any regular perturbation on the same probability space. -/
open MeasureTheory Filter Finset
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki
namespace Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a γ s t C D : ℝ}
    {u z : Spectrum} {f g : C(Torus,ℂ)} {m J : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

theorem wickshift (H : Cutoff ρ) (ha : 0 < a) (hγ : a < γ)
    {v : Ω → Little H γ} {Z : Ω → Spectrum} (hv : AEStronglyMeasurable v P)
    (hz : AEStronglyMeasurable Z P) (hr : ∀ᵐ x ∂P,
      RealSpectrum (coeff H γ (v x)) ∧ RealSpectrum (Z x))
    {W : ℕ → Ω → Little H (-a)}
    (h0 : ∀ᵐ x ∂P, coeff H (-a) (W 0 x) = fourierT 1)
    (hw : ∀ i, 1 ≤ i → i ≤ m → TendstoInMeasure P
      (fun J x => Chaos.power H (-a) D i false J (Z x)) atTop (W i)) :
    TendstoInMeasure P (fun J x => Chaos.power H (-a) D m false J (coeff H γ (v x) + Z x))
      atTop (fun x => translate (mixed_rule ha hγ).choose_spec H m (v x) (fun i => W i x)) := by
  have hu : ∀ i, i ≤ m → TendstoInMeasure P
      (fun J x => Chaos.power H (-a) D i false J (Z x)) atTop (W i) := by
    intro i hi
    by_cases hj : 1 ≤ i
    · exact hw i hj hi
    have : i = 0 := by omega
    subst i
    apply tendstoInMeasure_of_tendsto_ae (fun _ =>
      (Chaos.power_cont H _ _ _ _ _).comp_aestronglyMeasurable hz)
    filter_upwards [h0] with x hx
    rw [show W 0 x = Chaos.power H (-a) D 0 false 0 0 from
      coeff_injective H _ (hx.trans (constant_coeff _ _ _).symm)]
    exact tendsto_const_nhds.congr (fun J => (constant_power _ _ _ _ _).symm)
  have hM := ((continuous_pi (coeff_cont H γ)).comp_aestronglyMeasurable hv).add hz
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun J =>
    (Chaos.power_cont H _ _ _ _ J).comp_aestronglyMeasurable hM)).mpr
  intro φ hφ
  obtain ⟨ψ,hψ,ht⟩ := joint_sequence hu hφ
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [hr,ht] with x hx hx'
  have hJ := (hφ.comp hψ).tendsto_atTop
  have he := (smooth_tendsto H γ (v x)).comp (tendsto_natCast_atTop_atTop.comp hJ)
  refine (translate_limit H (mixed_rule ha hγ).choose_spec he hx').congr' ?_
  filter_upwards [hJ.eventually (eventually_gt_atTop 0)] with n hn
  exact (shift_identity H _ _ _ hx.1 hx.2 hn).symm

end Wick

end Kawasaki

