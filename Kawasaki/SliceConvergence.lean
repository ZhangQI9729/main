import Kawasaki.CutDifference
import Kawasaki.InitialExistence

/-! L⁸-time convergence in probability implies convergence in
measure on the product space, including for nonstationary solutions. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}

variable {W E : Type} [MeasurableSpace W] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {P : Measure W} [IsProbabilityMeasure P] {τ : Measure ℝ} [IsFiniteMeasure τ]
    {f : ℕ → W × ℝ → E} {g : W × ℝ → E}

theorem slices_measure (hm : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h : ∀ᵐ w ∂P, TendstoInMeasure τ (fun n t => f n (w,t)) atTop (fun t => g (w,t))) :
    TendstoInMeasure (P.prod τ) f atTop g := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let B (n : ℕ) := {z | ε ≤ dist (f n z) (g z)}
  have hb (n) : MeasurableSet (B n) := measurableSet_le measurable_const ((hm n).dist hg)
  have ht : Tendsto (fun n => ∫⁻ w, τ (Prod.mk w ⁻¹' B n) ∂P) atTop
      (𝓝 (∫⁻ _w, (0:ℝ≥0∞) ∂P)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ => τ univ)
      (fun n => measurable_measure_prodMk_left (hb n))
      (fun n => ae_of_all _ fun _ => measure_mono (subset_univ _)) (by simp [measure_ne_top])
    filter_upwards [h] with w hw
    exact (tendstoInMeasure_iff_dist.mp hw) ε hε
  simp only [lintegral_zero] at ht
  exact ht.congr fun n => (Measure.prod_apply (μ := P) (ν := τ) (hb n)).symm

theorem time_measure (hm : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hi : ∀ n w, MemLp (fun t => f n (w,t)) 8 τ)
    (hj : ∀ᵐ w ∂P, MemLp (fun t => g (w,t)) 8 τ)
    (hl : TendstoInMeasure P (fun n => asTimeLp τ 8 (f n)) atTop (asTimeLp τ 8 g)) :
    TendstoInMeasure (P.prod τ) f atTop g := by
  haveI : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩
  apply (exists_seq_tendstoInMeasure_atTop_iff fun n => (hm n).aestronglyMeasurable).mpr
  intro φ hφ
  obtain ⟨ψ,hψ,hh⟩ := (hl.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  have he : TendstoInMeasure (P.prod τ) (fun n => f (φ (ψ n))) atTop g := by
    apply slices_measure (fun _ => hm _) hg
    filter_upwards [hh,hj] with w hw hw'
    refine TendstoInMeasure.congr (fun j => ?_) ?_ (tendstoInMeasure_of_tendsto_Lp hw)
    · simp only [Function.comp_apply,asTimeLp_eq (hi _ _)]
      exact (hi _ _).coeFn_toLp
    rw [asTimeLp_eq hw']
    exact hw'.coeFn_toLp
  obtain ⟨θ,hθ,hθ'⟩ := he.exists_seq_tendsto_ae
  exact ⟨ψ ∘ θ,hψ.comp hθ,hθ'⟩

variable {Y : FieldVersions H W} {U : WickMap H} {r : ℕ} {T : ℝ}

theorem wick_product_limit (hu : Measurable U) (h : SolutionWick P Y D r U) (ht : 0 ≤ T) :
    TendstoInMeasure (P.prod (volume.restrict (Ioc 0 T)))
      (fun j => wickField H (-1) (-(1/8)) D r j ∘ Y.base) atTop (U ∘ Y.base) := by
  have hm : Measurable Y.base := Y.joint zero_lt_one
  refine time_measure (fun n => (wickField_cont _ _ _ _ _ _).measurable.comp hm)
    (hu.comp hm) (fun n w => ?_) (h T ht).1 (h T ht).2
  exact time_cont_lp ((wickField_cont _ _ _ _ _ _).comp (Y.state_cont zero_lt_one w)).continuousOn _

end Kawasaki.Comparison

