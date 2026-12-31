import Kawasaki.PolynomialMoments

/-! Passage to the limit in moments, allowing null exceptional sets
and bounds valid only on a tail of the sequence. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Kawasaki
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem fatou_moment {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ}
    (hm : ∀ n, Measurable (f n)) (hp : ∀ n w, 0 ≤ f n w) (hi : ∀ n, Integrable (f n) μ)
    (hu : ∀ᶠ n in atTop, (∫ w, f n w ∂μ) ≤ C) (hg : Measurable g)
    (hl : ∀ᵐ w ∂μ, Tendsto (fun n => f n w) atTop (𝓝 (g w))) :
    Integrable g μ ∧ (∫ w, g w ∂μ) ≤ C := by
  obtain ⟨n,hn⟩ := hu.exists
  have hc := (integral_nonneg (hp n) (μ := μ)).trans hn
  have hg' : 0 ≤ᶠ[ae μ] g := hl.mono fun w hw => ge_of_tendsto' hw fun j => hp j w
  have hb : ∫⁻ w, ENNReal.ofReal (g w) ∂μ ≤ ENNReal.ofReal C := by
    refine le_trans ?_ ((lintegral_liminf_le (μ := μ)
      (fun n => (hm n).ennreal_ofReal)).trans ?_)
    · exact lintegral_mono_ae (hl.mono fun _ hw =>
        (ENNReal.tendsto_ofReal hw).liminf_eq.symm.le)
    · refine liminf_le_of_le (h := ?_)
      intro b h
      obtain ⟨j,hj,hj'⟩ := (h.and hu).exists
      exact hj.trans ((ofReal_integral_eq_lintegral_ofReal (hi j)
        (Eventually.of_forall (hp j))).symm.le.trans (ENNReal.ofReal_le_ofReal hj'))
  have hi' : Integrable g μ :=
    ⟨hg.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hg').mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hg'] at hb
  exact ⟨hi',(ENNReal.ofReal_le_ofReal_iff hc).mp hb⟩

variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsFiniteMeasure μ] {f : ℕ → Ω → E} {g : Ω → E}

def MomentCauchy (μ : Measure Ω) (f : ℕ → Ω → E) :=
  ∀ p : ℝ, 1 ≤ p → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
    (∫ x, ‖f i x - f j x‖ ^ p ∂μ) ≤ ε

def MomentLimit (μ : Measure Ω) (f : ℕ → Ω → E) (g : Ω → E) :=
  ∀ p : ℝ, 1 ≤ p → Tendsto (fun n => ∫ x, ‖f n x - g x‖ ^ p ∂μ) atTop (𝓝 0)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem MomentCauchy.probability (hc : MomentCauchy μ f) (hi : ∀ n, AllLp μ (f n)) :
    CauchyInProbability μ f := by
  intro ε hε δ hδ
  by_cases h : δ = ∞
  · exact ⟨0,fun _ _ _ _ => h ▸ le_top⟩
  have hd := ENNReal.toReal_pos hδ.ne' h
  obtain ⟨N,hN⟩ := hc 1 le_rfl (ε*δ.toReal) (by positivity)
  refine ⟨N,fun i hai j haj => ?_⟩
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) h]
  have hh := hN _ hai _ haj
  simp only [Real.rpow_one] at hh
  simp only [dist_eq_norm]
  exact le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) ((hi i).sub (hi j)).integrable.norm ε).trans hh) hε

theorem MomentCauchy.limit (hc : MomentCauchy μ f)
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n, AllLp μ (f n)) (hg : Measurable g)
    {u : ℕ → ℕ} (hu : StrictMono u) (hl : ∀ᵐ x ∂μ, Tendsto (fun n => f (u n) x) atTop (𝓝 (g x))) :
    AllLp μ g ∧ MomentLimit μ f g := by
  have hF (p : ℝ) (hp : 1 ≤ p) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, Integrable (fun x => ‖f i x - g x‖ ^ p) μ ∧
        (∫ x, ‖f i x - g x‖ ^ p ∂μ) ≤ ε := by
    have hp' : 0 ≤ p := zero_le_one.trans hp
    obtain ⟨N,hN⟩ := hc p hp ε hε
    filter_upwards [eventually_ge_atTop N] with i hi'
    exact fatou_moment (f := fun n x => ‖f i x - f (u n) x‖ ^ p)
      (fun n => ((hm i).sub (hm _)).norm.pow_const _) (fun _ _ => by positivity)
      (fun n => ((hi i).sub (hi _)).norm_rpow hp')
      ((hu.tendsto_atTop.eventually (eventually_ge_atTop N)).mono fun n hn => hN i hi' (u n) hn)
      (((hm i).sub hg).norm.pow_const _) (hl.mono fun x hx =>
        (tendsto_const_nhds.sub hx).norm.rpow_const (.inr hp'))
  constructor
  · apply AllLp.of_pow hg.aestronglyMeasurable
    intro j
    by_cases hj : j = 0
    · simp [hj]
    have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    obtain ⟨n,hj'',_⟩ := (hF j hj' 1 zero_lt_one).exists
    have he := (integrable_norm_rpow_iff ((hm n).sub hg).aestronglyMeasurable
      (p := (j:ℝ≥0∞)) (by exact_mod_cast hj) (by finiteness)).mp (by
        rw [ENNReal.toReal_natCast]; exact hj'')
    have hI := (hi n _ (ENNReal.natCast_ne_top j)).sub he
    simpa only [Pi.sub_def,sub_sub_cancel] using hI.integrable_norm_pow'
  · intro p hp
    apply tendsto_order.mpr
    refine ⟨fun c hc => Eventually.of_forall fun i =>
      hc.trans_le (integral_nonneg fun _ => by positivity),fun c hc => ?_⟩
    exact (hF p hp _ (half_pos hc)).mono fun _ he => he.2.trans_lt (half_lt_self hc)

end Kawasaki
