import Kawasaki.EnergyOUContraction

/-! Exponential decay of Lipschitz test differences, uniformly truncated by their oscillation. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A M T D C K L t : ℝ}
  {ht : 0 ≤ T} {X Y : Trajectory T} {p q : Phase} {i : RealMode} {n : ℕ}
  {w v : Noise T} {φ : ℕ → ℕ}
  {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ m} {B : RealMode → ℝ → W → ℝ} {σ : ℝ} {G : ℝ → ℝ}
open scoped BoundedContinuousFunction
variable {f : Phase →ᵇ ℝ} {c : ℝ≥0} {F : Family H M D ν A 0 σ} {μ : ProbabilityMeasure Phase}

theorem Evolution.ou_test (E : Evolution H M D ν A 0 σ T) (hA : A < 4*π^2*ν)
    (hf : LipschitzWith c f) (hK : ∀ p q, dist (f p) (f q) ≤ K) (p q : Phase) :
    ‖E.applyTest f p - E.applyTest f q‖ ≤
      min K (c * (OU.kernel (stableConstant ν A) T 0 * ‖p-q‖)) := by
  have hi (p) : Integrable (fun w => f (E.finish p w)) E.Q :=
    Integrable.of_bound (f.continuous.measurable.comp (E.finish_meas p)).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  rw [E.apply_eq,E.apply_eq,← integral_sub (hi p) (hi q)]
  refine (norm_integral_le_of_norm_le_const (C := min K
    (c * (OU.kernel (stableConstant ν A) T 0 * ‖p-q‖))) ?_).trans_eq (by rw [probReal_univ,mul_one])
  filter_upwards [E.ou_contraction hA] with w hw
  exact le_min (by rw [← dist_eq_norm]; exact hK _ _) ((hf.norm_sub_le _ _).trans
    (mul_le_mul_of_nonneg_left (hw p q) (NNReal.coe_nonneg _)))

theorem Family.ou_integral (F : Family H M D ν A 0 σ) (hA : A < 4*π^2*ν)
    (hi : F.Invariant μ.toMeasure) (hf : LipschitzWith c f)
    (hK : ∀ p q, dist (f p) (f q) ≤ K) (p : Phase) :
    Tendsto (fun t : ℝ≥0 => ∫ x, f x ∂F.kernel t p) atTop (𝓝 (∫ x, f x ∂μ.toMeasure)) := by
  let g (t : ℝ≥0) := (F.atTime t t.property).applyTest f
  have hd : Tendsto (fun t : ℝ≥0 => OU.kernel (stableConstant ν A) t 0) atTop (𝓝 0) :=
    (OU.decay (stableConstant_pos (F.atTime 0 le_rfl).G.hn hA)).comp
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hx (q) : Tendsto (fun t => g t p - g t q) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun t : ℝ≥0 => ((F.atTime t t.property).ou_test hA hf hK p q).trans
      (min_le_right _ _))
    simpa using (hd.mul_const ‖p-q‖).const_mul (c:ℝ)
  have he := tendsto_integral_filter_of_dominated_convergence
    (μ := μ.toMeasure) (F := fun t q => g t p - g t q) (f := fun _ => (0:ℝ)) (fun _ => K)
    (Eventually.of_forall fun t => (continuous_const.sub (g t).continuous).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ fun q =>
      ((F.atTime t t.property).ou_test hA hf hK p q).trans (min_le_left _ _))
    (integrable_const _) (ae_of_all _ hx)
  rw [integral_zero] at he
  have hm (t : ℝ≥0) : (∫ q, g t p - g t q ∂μ.toMeasure) =
      (∫ x, f x ∂F.kernel t p) - ∫ x, f x ∂μ.toMeasure := by
    rw [integral_sub (integrable_const _) ((g t).integrable _),integral_const,probReal_univ,one_smul]
    have hh := kernel_test (κ := F.kernel t) (μ := μ.toMeasure) (f.integrable _)
    rw [hi t] at hh
    rw [hh]
    rfl
  simp_rw [hm] at he
  simpa using he.add_const (∫ x, f x ∂μ.toMeasure)

end Kawasaki.Energy

