import Kawasaki.EnergyDensityLimit

/-! Real expectations for a weighted image law and the Fatou bound for its continuous tests. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Kawasaki.Energy
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G S A : Ω → ℝ} {X Y : Ω → Ω} {K t u x y : ℝ}
    {f : ℕ → Ω → ℝ} {Z : ℕ → Ω → Ω}


theorem Weighted.integral (h : Weighted P id Y (fun w => ENNReal.ofReal (S w)))
    (hy : Measurable Y) (hs : Measurable S) (hp : ∀ w, 0 ≤ S w) (hF : Measurable F) :
    (∫ w, S w * F (Y w) ∂P) = ∫ w, F w ∂P := by
  have he := h.law measurable_id hy hs.ennreal_ofReal
  rw [Measure.map_id] at he
  conv_rhs => rw [← he,integral_map hy.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hs.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]

theorem weighted_int (hs : Integrable S P) (hy : Measurable Y)
    (hf : Measurable F) (hb : ∀ w, |F w| ≤ K) : Integrable (fun w => S w * F (Y w)) P := by
  refine (hs.norm.mul_const K).mono'
    (hs.aestronglyMeasurable.mul (hf.comp hy).aestronglyMeasurable) ?_
  exact ae_of_all _ fun w => by
    rw [norm_mul,Real.norm_eq_abs (F _)]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

variable [TopologicalSpace Ω] [BorelSpace Ω]

theorem shift_fatou
    (hw : ∀ n, Weighted P id (Z n) (fun w => ENNReal.ofReal (f n w)))
    (hm : ∀ n, Measurable (Z n)) (hz : Measurable Y)
    (hf : ∀ n, Measurable (f n)) (hp : ∀ n w, 0 ≤ f n w) (hi : ∀ n, Integrable (f n) P)
    (hs : Measurable S)
    (hl : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 (S w)))
    (ht : ∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (𝓝 (Y w)))
    (hc : Continuous F) (hF : ∀ w, 0 ≤ F w) (hb : ∀ w, |F w| ≤ K) :
    Integrable (fun w => S w * F (Y w)) P ∧ (∫ w, S w * F (Y w) ∂P) ≤ ∫ w, F w ∂P := by
  refine fatou_moment (fun n => (hf n).mul (hc.measurable.comp (hm n)))
    (fun n w => mul_nonneg (hp n w) (hF _)) (fun n => weighted_int (F := F) (Y := Z n) (hi n) (hm n) hc.measurable hb)
    (Eventually.of_forall fun n => ((hw n).integral (hm n) (hf n) (hp n) hc.measurable).le)
    (hs.mul (hc.measurable.comp hz)) ?_
  filter_upwards [hl,ht] with w h₁ h₂
  exact h₁.mul ((hc.tendsto _).comp h₂)

end Kawasaki.Energy

