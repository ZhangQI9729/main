import Kawasaki.PowerTranslation
import Kawasaki.WickShiftPath

/-! Real-radius Hermite translation and the joint subsequence argument. -/
open MeasureTheory Filter Finset
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a γ s t C D R : ℝ}
    {u z : Spectrum} {m : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
variable {I : Type*} [TopologicalSpace I] [CompactSpace I]

theorem radial_sequence {E : Type*} [MetricSpace E] {f : ℕ → ℝ → Ω → E} {w : ℕ → Ω → E}
    {g : ℝ → Ω → E} {Y : Ω → E}
    (hf : ∀ i, i ≤ m → TendstoInMeasure P (f i) atTop (w i))
    (hg : ∀ R, AEStronglyMeasurable (g R) P)
    (h : ∀ r : ℕ → ℝ, Tendsto r atTop atTop → ∀ᵐ x ∂P,
      (∀ i, i ≤ m → Tendsto (fun n => f i (r n) x) atTop (𝓝 (w i x))) →
        Tendsto (fun n => g (r n) x) atTop (𝓝 (Y x))) :
    TendstoInMeasure P g atTop Y := by
  intro ε hε
  apply Chaos.tendsto_of_unitRadii
  intro r hr
  have hr' : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun n => (hr n).1) tendsto_natCast_atTop_atTop
  suffices TendstoInMeasure P (fun n => g (r n)) atTop Y from this ε hε
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => hg (r n))).mpr
  intro φ hφ
  obtain ⟨ψ,hψ,hu⟩ := joint_sequence (f := fun i n => f i (r n))
    (fun i hi => (hf i hi).comp hr') hφ
  refine ⟨ψ,hψ,?_⟩
  exact hu.mp (h _ (hr'.comp (hφ.comp hψ).tendsto_atTop))

theorem powerAt_first (H : Cutoff ρ) (γ D : ℝ) (hR : 0 < R) (u : Spectrum) :
    Chaos.powerAt H γ D 1 false R u = smoothApprox H γ R u := by
  apply coeff_injective H γ
  rw [Chaos.powerAt_coeff,Chaos.polynomialAt,hermiteT,Chaos.cutAt_smooth,
    smooth_coeff H _ hR,lowPass,fourierT_trig (H.cut_covers hR _)]

theorem powerAt_zero (H : Cutoff ρ) (s D R : ℝ) (z : Spectrum) :
    coeff H s (Chaos.powerAt H s D 0 false R z) = fourierT 1 := by
  rw [Chaos.powerAt_coeff,Chaos.polynomialAt,hermiteT]

theorem shift_at (H : Cutoff ρ) (r : ProductRule γ s C) (D : ℝ) (m : ℕ)
    (hu : RealSpectrum u) (hz : RealSpectrum z) (hR : 0 < R) :
    Chaos.powerAt H s D m false R (u + z) =
      translate r H m (smoothApprox H γ R u) (fun i => Chaos.powerAt H s D i false R z) := by
  rw [power_shift H r D m hu hz,powerAt_first H _ _ hR]

omit [IsFiniteMeasure P] in
theorem measure_of_ae_same {E : Type*} [MetricSpace E] {f : ℝ → Ω → E} {g : Ω → E}
    (h : ∀ R, g =ᵐ[P] f R) : TendstoInMeasure P f atTop g := by
  intro ε hε
  refine tendsto_const_nhds.congr fun R => Eq.symm ?_
  apply measure_mono_null _ (ae_iff.mp (h R))
  intro x hx hg
  exact hε.not_ge (by simpa only [Set.mem_setOf_eq,← hg,edist_self] using hx)

theorem wickshift_real (H : Cutoff ρ) (ha : 0 < a) (hγ : a < γ)
    {v : Ω → Little H γ} {Z : Ω → Spectrum} (hv : AEStronglyMeasurable v P)
    (hz : AEStronglyMeasurable Z P) (hr : ∀ᵐ x ∂P,
      RealSpectrum (coeff H γ (v x)) ∧ RealSpectrum (Z x))
    {W : ℕ → Ω → Little H (-a)}
    (h0 : ∀ᵐ x ∂P, coeff H (-a) (W 0 x) = fourierT 1)
    (hw : ∀ i, 1 ≤ i → i ≤ m → TendstoInMeasure P
      (fun J x => Chaos.powerAt H (-a) D i false J (Z x)) atTop (W i)) :
    TendstoInMeasure P (fun J x => Chaos.powerAt H (-a) D m false J (coeff H γ (v x) + Z x))
      atTop (fun x => translate (mixed_rule ha hγ).choose_spec H m (v x) (fun i => W i x)) := by
  have hu : ∀ i, i ≤ m → TendstoInMeasure P
      (fun J x => Chaos.powerAt H (-a) D i false J (Z x)) atTop (W i) := by
    intro i hi
    by_cases hj : 1 ≤ i
    · exact hw i hj hi
    have : i = 0 := by omega
    subst i
    apply measure_of_ae_same
    intro R
    filter_upwards [h0] with x hx
    exact coeff_injective H _ (hx.trans (powerAt_zero _ _ _ _ _).symm)
  have hM := ((continuous_pi (coeff_cont H γ)).comp_aestronglyMeasurable hv).add hz
  apply radial_sequence hu (fun R =>
    (Chaos.powerAt_cont H _ _ _ _ R).comp_aestronglyMeasurable hM)
  intro r hr'
  filter_upwards [hr] with x hx
  intro hw'
  have he := (smooth_tendsto H γ (v x)).comp hr'
  refine (translate_limit H (mixed_rule ha hγ).choose_spec he hw').congr' ?_
  filter_upwards [hr'.eventually (eventually_gt_atTop 0)] with n hn
  exact (shift_at H _ _ _ hx.1 hx.2 hn).symm

end Kawasaki.Wick

