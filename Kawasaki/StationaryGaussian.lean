import Kawasaki.NoiseLaw
import Kawasaki.NormalWave

/-! Identification of an invariant marginal by comparison with
asymptotically Gaussian random variables on the same space.
No moment assumption on the initial marginal is required. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}
open Finset
variable [Fintype ι]

omit [IsProbabilityMeasure P] in
theorem dual_integral {X : W → ι → ℝ} (hX : Measurable X) (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual (P.map X) L = ∫ w, charWave (L (X w)) ∂P := by
  rw [charFunDual_apply,integral_map hX.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ι → ℝ => Complex.exp ((L x:ℂ)*Complex.I)) _)]
  rfl

theorem dual_error {X Z : ℕ → W → ι → ℝ} (hx : ∀ n, Measurable (X n))
    (hz : ∀ n, Measurable (Z n))
    (he : ∀ᵐ w ∂P, Tendsto (fun n => X n w - Z n w) atTop (𝓝 0))
    (L : StrongDual ℝ (ι → ℝ)) :
    Tendsto (fun n => charFunDual (P.map (X n)) L - charFunDual (P.map (Z n)) L)
      atTop (𝓝 0) := by
  let f (n : ℕ) (w : W) := charWave (L (X n w))
  let g (n : ℕ) (w : W) := charWave (L (Z n w))
  have hf (n) : Integrable (f n) P := Integrable.of_bound
    (charWave_cont.measurable.comp (L.continuous.measurable.comp (hx n))).aestronglyMeasurable
      1 (ae_of_all _ fun _ => (norm_charWave _).le)
  have hg (n) : Integrable (g n) P := Integrable.of_bound
    (charWave_cont.measurable.comp (L.continuous.measurable.comp (hz n))).aestronglyMeasurable
      1 (ae_of_all _ fun _ => (norm_charWave _).le)
  have hzero : ∀ᵐ w ∂P, Tendsto (fun n => f n w - g n w) atTop (𝓝 0) := by
    filter_upwards [he] with w hw
    have hl := ((L.continuous.tendsto 0).comp hw).abs
    simp only [map_zero,abs_zero,Function.comp_apply,map_sub] at hl
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
      (fun n => norm_nonneg _) (fun n => wave_lipschitz _ _) hl)
  have hu := tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ))
    (F := fun n w => f n w - g n w) (f := fun _ => (0:ℂ))
    (fun n => ((hf n).sub (hg n)).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all P fun w => (norm_sub_le _ _).trans (by simp [f,g]; norm_num)) hzero
  simp_rw [integral_sub (hf _) (hg _),integral_zero] at hu
  simp_rw [dual_integral (hx _),dual_integral (hz _)]
  exact hu

theorem stationary_normal {X Z : ℕ → W → ι → ℝ} {r : ℕ → ι → ℝ}
    (hx : ∀ n, Measurable (X n)) (hz : ∀ n, Measurable (Z n))
    (hstationary : ∀ n, P.map (X n) = P.map (X 0))
    (hlaw : ∀ n, P.map (Z n) = normalProduct (r n))
    (hr : ∀ n i, 0 ≤ r n i) (hv : ∀ i, 0 ≤ v i)
    (hl : ∀ i, Tendsto (fun n => r n i) atTop (𝓝 (v i)))
    (he : ∀ᵐ w ∂P, Tendsto (fun n => X n w - Z n w) atTop (𝓝 0)) :
    P.map (X 0) = normalProduct v := by
  classical
  apply Measure.ext_of_charFunDual
  funext L
  have hh := dual_error hx hz he L
  simp_rw [hstationary,hlaw,normalProduct_transform (hr _)] at hh
  have hm := tendsto_finset_sum univ fun i _ => (hl i).const_mul (dualCoeff L i ^ 2)
  have hu := (((Complex.continuous_ofReal.tendsto _).comp hm).neg.div_const 2).cexp
  rw [normalProduct_transform hv]
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((tendsto_const_nhds (x := charFunDual (P.map (X 0)) L)).sub hu) hh)

end Kawasaki
