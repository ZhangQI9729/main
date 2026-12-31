import Kawasaki.EnergyShiftIntegral

/-! A normalized almost sure limit of weighted image laws preserves all bounded continuous tests. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Kawasaki.Energy
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G S A : Ω → ℝ} {X Y : Ω → Ω} {K t u x y : ℝ}
    {f : ℕ → Ω → ℝ} {Z : ℕ → Ω → Ω}
variable [TopologicalSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure P]


theorem shift_expectation_le
    (hw : ∀ n, Weighted P id (Z n) (fun w => ENNReal.ofReal (f n w)))
    (hm : ∀ n, Measurable (Z n)) (hz : Measurable Y)
    (hf : ∀ n, Measurable (f n)) (hp : ∀ n w, 0 ≤ f n w) (hi : ∀ n, Integrable (f n) P)
    (hs : Measurable S) (hi' : Integrable S P) (he : (∫ w, S w ∂P) = 1)
    (hl : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 (S w)))
    (ht : ∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (𝓝 (Y w))) (F : Ω →ᵇ ℝ) :
    (∫ w, S w * F (Y w) ∂P) ≤ ∫ w, F w ∂P := by
  have hF (w) : |F w| ≤ ‖F‖ := F.norm_coe_le_norm w
  have hn (w) : 0 ≤ F w + ‖F‖ := by linarith [(abs_le.mp (hF w)).1]
  have hb (w) : |F w + ‖F‖| ≤ ‖F‖ + ‖F‖ := by
    rw [abs_of_nonneg (hn w)]
    exact add_le_add (le_trans (le_abs_self _) (hF _)) le_rfl
  have hh := (shift_fatou hw hm hz hf hp hi hs hl ht (F.continuous.add continuous_const) hn hb).2
  have hh' := weighted_int (Y := Y) (F := F) hi' hz F.continuous.measurable hF
  simp only [Pi.add_apply,mul_add] at hh
  rw [integral_add hh' (hi'.mul_const _),integral_mul_const,he,one_mul,
    integral_add (F.integrable P) (integrable_const _),integral_const,probReal_univ,one_smul] at hh
  exact le_of_add_le_add_right hh

theorem weighted_limit [TopologicalSpace.PseudoMetrizableSpace Ω]
    (hw : ∀ n, Weighted P id (Z n) (fun w => ENNReal.ofReal (f n w)))
    (hm : ∀ n, Measurable (Z n)) (hz : Measurable Y)
    (hf : ∀ n, Measurable (f n)) (hp : ∀ n w, 0 ≤ f n w) (hi : ∀ n, Integrable (f n) P)
    (hs : Measurable S) (hpos : ∀ w, 0 ≤ S w) (hi' : Integrable S P) (he : (∫ w, S w ∂P) = 1)
    (hl : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 (S w)))
    (ht : ∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (𝓝 (Y w))) :
    Weighted P id Y (fun w => ENNReal.ofReal (S w)) := by
  let μ := P.withDensity (fun w => ENNReal.ofReal (S w))
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [show μ = _ from rfl,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hpos),he,ENNReal.ofReal_one]
  refine weighted_of_law ?_ measurable_id hz hs.ennreal_ofReal
  rw [Measure.map_id]
  suffices hh : (⟨μ.map Y,inferInstance⟩ : FiniteMeasure Ω) = ⟨P,inferInstance⟩ from
    congrArg (fun m : FiniteMeasure Ω => (m : Measure Ω)) hh
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro F
  change (∫ w, F w ∂μ.map Y) = ∫ w, F w ∂P
  rw [integral_map hz.aemeasurable F.continuous.measurable.aestronglyMeasurable]
  unfold μ
  rw [integral_withDensity_eq_integral_toReal_smul hs.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul]
  have hh := shift_expectation_le hw hm hz hf hp hi hs hi' he hl ht
  refine le_antisymm (hh F) ?_
  simpa only [BoundedContinuousFunction.neg_apply,mul_neg,integral_neg,neg_le_neg_iff] using hh (-F)

end Kawasaki.Energy

