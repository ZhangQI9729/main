import Kawasaki.PathIntegral

/-! Adapted versions of uniform limits in probability, including
nonmeasurable suprema through outer probability. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {T : ℝ} {F : ℕ → ℝ → W → ℝ} {A B : ℝ → W → ℝ}

def discrepancy (T δ : ℝ) (A B : ℝ → W → ℝ) :=
  {w | ∃ t ∈ Icc 0 T, δ < dist (A t w) (B t w)}

def UniformProb (P : Measure W) (T : ℝ) (F : ℕ → ℝ → W → ℝ) (A : ℝ → W → ℝ) :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun j => P.real (discrepancy T δ A (F j))) atTop (𝓝 0)

structure AdaptedVersion (P : Measure W) (𝓕 : Filtration ℝ m) (T : ℝ)
    (A B : ℝ → W → ℝ) : Prop where
  zero : B 0 = 0
  adapted : ∀ t ∈ Icc 0 T, Measurable[𝓕 t] (B t)
  cont : ∀ᵐ w ∂P, ContinuousOn (fun t => B t w) (Icc 0 T)
  equal : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, B t w = A t w

theorem UniformProb.extract (h : UniformProb P T F A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂P,
      TendstoUniformlyOn (fun j t => F (φ j) t w) (fun t => A t w) atTop (Icc 0 T) := by
  let D (k n : ℕ) := discrepancy T (1/((k:ℝ)+1)) A (F n)
  have ht (k) : Tendsto (fun n => P (D k n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,ofReal_measureReal (measure_ne_top _ _)] using
      ENNReal.tendsto_ofReal (h (1/((k:ℝ)+1)) (by positivity))
  have he (k) : ∀ᶠ n in atTop, P (D k n) ≤ (2:ℝ≥0∞)⁻¹ ^ k :=
    (ht k).eventually (ge_mem_nhds (pos_iff_ne_zero.mpr (pow_ne_zero k (by simp))))
  obtain ⟨φ,hφ,hb⟩ := extraction_forall_of_eventually he
  have hf : (∑' k, P (D k (φ k))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    simp [ENNReal.tsum_geometric,ENNReal.one_sub_inv_two]
  refine ⟨φ,hφ,?_⟩
  filter_upwards [ae_eventually_notMem hf] with w hw
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hw,(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε)] with k hk hδ t ht'
  exact lt_of_le_of_lt (le_of_not_gt fun hbad => hk ⟨t,ht',hbad⟩) hδ

theorem UniformProb.version (h : UniformProb P T F A) (𝓕 : Filtration ℝ m)
    (h₀ : ∀ j, F j 0 = 0)
    (hm : ∀ j t, t ∈ Icc 0 T → Measurable[𝓕 t] (F j t))
    (hc : ∀ j w, ContinuousOn (fun t => F j t w) (Icc 0 T)) :
    ∃ B, AdaptedVersion P 𝓕 T A B := by
  obtain ⟨φ,_,he⟩ := h.extract
  let B (t : ℝ) (w : W) := limUnder atTop (fun j => F (φ j) t w)
  have hb : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, B t w = A t w :=
    he.mono fun _ hw _ ht => (hw.tendsto_at ht).limUnder_eq
  refine ⟨B,?_,?_,?_,hb⟩
  · funext w
    exact (show Tendsto (fun j => F (φ j) 0 w) atTop (𝓝 0) by simpa only [h₀,Pi.zero_apply]
      using (tendsto_const_nhds (f := atTop (α := ℕ)) (x := (0:ℝ)))).limUnder_eq
  · intro t ht
    exact (@StronglyMeasurable.limUnder ℕ W ℝ (𝓕 t) _ _ _ atTop _ (fun j => F (φ j) t) _
      (fun j => (hm _ t ht).stronglyMeasurable)).measurable
  filter_upwards [he,hb] with w hw he'
  exact (hw.continuousOn (Frequently.of_forall (fun j => hc (φ j) w))).congr (fun _ ht => he' _ ht)

omit [IsProbabilityMeasure P] in
theorem UniformProb.congr (h : UniformProb P T F A)
    (he : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, B t w = A t w) : UniformProb P T F B := by
  intro δ hd
  apply (h δ hd).congr
  intro j
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [he] with w hw
  simp only [discrepancy]
  exact propext (exists_congr fun t => and_congr_right fun ht => by rw [hw t ht])

end Kawasaki
