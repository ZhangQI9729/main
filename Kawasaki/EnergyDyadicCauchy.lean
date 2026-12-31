import Kawasaki.EnergyPredictableEnergy

/-! Completeness in L² for the actual adapted Gaussian sums. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {T σ R K L t s a u : ℝ} {p q : Phase} {i : RealMode}
    {l h m : Window T} {w v : Noise T} {Q : Measure (Noise T)}
    {b b₁ b₂ : Noise T → ℝ → Phase} {S S₁ S₂ : Noise T → ℝ}
    {U U₁ U₂ : Noise T → Noise T} {j n k : ℕ}

variable {ht : 0 ≤ T} {B : Noise T → ℝ → Phase}
    {f : ℕ → Noise T → ℝ → Phase} {V : ℕ → Noise T → ℝ} {Y : ℕ → Noise T → Noise T}


theorem variance_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ} (h : MemLp g 2 P) :
    ‖h.toLp g‖^2 = ∫ w, g w ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with w hw
  rw [hw,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem DyadicIto.distance_sq [IsProbabilityMeasure Q] (ht : 0 ≤ T)
    (g : DyadicIto Q σ R n ⟨0,le_rfl,ht⟩ h b₁ S₁)
    (g' : DyadicIto Q σ R k ⟨0,le_rfl,ht⟩ h b₂ S₂)
    (hQ : Wiener T σ Q) (hσ : 0 < σ) (hR : 0 ≤ R)
    (h₁ : MemLp S₁ 2 Q) (h₂ : MemLp S₂ 2 Q) :
    dist (h₁.toLp S₁) (h₂.toLp S₂) ^ 2 = ∫ w, action T ((b₁-b₂) w) / σ ∂Q := by
  rw [dist_eq_norm,← h₁.toLp_sub h₂,variance_norm]
  exact ((g.sub g').isometry ht hQ hσ (add_nonneg hR hR)).2

theorem dyadic_cauchy [IsProbabilityMeasure Q]
    (g : ∀ n, DyadicIto Q σ R n ⟨0,le_rfl,ht⟩ h (f n) (V n))
    (hl : ∀ w, ∀ᵐ t ∂timeLaw T, Tendsto (fun n => f n w t) atTop (𝓝 (B w t)))
    (hQ : Wiener T σ Q) (hσ : 0 < σ) (hR : 0 ≤ R) (hv : ∀ n, MemLp (V n) 2 Q) :
    CauchySeq (fun n => (hv n).toLp (V n)) := by
  let d (p : ℕ × ℕ) := f p.1 - f p.2
  have hd (p : ℕ × ℕ) := (g p.1).sub (g p.2)
  have he : Tendsto (fun p => ∫ w, action T (d p w)/σ ∂Q) atTop (𝓝 0) := by
    rw [← integral_zero (μ := Q) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => T*(R+R)^2/σ)
    · exact Eventually.of_forall fun p =>
        ((action_measurable (hd p).control_meas).div_const _).aestronglyMeasurable
    · exact Eventually.of_forall fun p => ae_of_all _ fun w => by
        rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (action_nn _ _) hσ.le)]
        exact div_le_div_of_nonneg_right ((hd p).action_bound w) hσ.le
    · exact integrable_const _
    exact ae_of_all _ fun w => by
      simpa only [zero_div,d,Pi.sub_apply] using (action_pair_limit
        (fun n => (g n).lp w) (fun n => (g n).bound w) (hl w)).div_const σ
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hh := he.sqrt
  rw [Real.sqrt_zero] at hh
  refine hh.congr fun p => ?_
  rw [show (∫ w, action T (d p w)/σ ∂Q) = _ from
    ((g p.1).distance_sq ht (g p.2) hQ hσ hR (hv p.1) (hv p.2)).symm,sqrt_sq dist_nonneg]

end Kawasaki.Energy

