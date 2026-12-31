import Kawasaki.EnergyItoLimit

/-! Isometry and independence from the approximating sequence for the stopped integral. -/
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


theorem expected_action [IsProbabilityMeasure Q] (hσ : 0 < σ)
    {k : ℕ → ℕ} (g : ∀ n, DyadicIto Q σ R (k n) l h (f n) (V n))
    (hl : ∀ w, ∀ᵐ t ∂timeLaw T, Tendsto (fun n => f n w t) atTop (𝓝 (B w t))) :
    Tendsto (fun n => ∫ w, action T (f n w)/σ ∂Q) atTop
      (𝓝 (∫ w, action T (B w)/σ ∂Q)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => T*R^2/σ)
  · exact fun n => ((action_measurable (g n).control_meas).div_const _).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (action_nn _ _) hσ.le)]
      exact div_le_div_of_nonneg_right ((g n).action_bound w) hσ.le
  exact ae_of_all _ fun w => (action_limit (fun n => (g n).lp w)
    (fun n => (g n).bound w) (hl w)).div_const _

theorem ItoIntegral.isometry [IsProbabilityMeasure Q]
    (g : ItoIntegral ht Q σ R B S) (hQ : Wiener T σ Q) (hσ : 0 < σ) (hR : 0 ≤ R) :
    (∫ w, S w ^ 2 ∂Q) = ∫ w, action T (B w)/σ ∂Q := by
  obtain ⟨f,V,hv,hf,hl,ht'⟩ := g.approx
  rw [← variance_norm g.lp]
  apply tendsto_nhds_unique (ht'.norm.pow 2)
  refine (expected_action hσ (k := id) hf hl).congr fun n => ?_
  rw [variance_norm]
  exact ((hf n).isometry ht hQ hσ hR).2.symm

theorem ItoIntegral.sub {B' : Noise T → ℝ → Phase}
    (g : ItoIntegral ht Q σ R B S₁) (g' : ItoIntegral ht Q σ K B' S₂) :
    ItoIntegral ht Q σ (R+K) (B-B') (S₁-S₂) := by
  obtain ⟨f,V,hv,hf,hl,ht'⟩ := g.approx
  obtain ⟨f',V',hv',hf',hl',ht''⟩ := g'.approx
  refine ⟨g.meas.sub g'.meas,g.lp.sub g'.lp,fun n => f n - f' n,fun n => V n - V' n,
    fun n => (hv n).sub (hv' n),fun n => (hf n).sub_same (hf' n),fun w => ?_,?_⟩
  · filter_upwards [hl w,hl' w] with t ha hb
    exact ha.sub hb
  have he (n) := (hv n).toLp_sub (hv' n)
  simp_rw [he,g.lp.toLp_sub g'.lp]
  exact ht'.sub ht''

theorem ItoIntegral.unique [IsProbabilityMeasure Q] (g : ItoIntegral ht Q σ R B S₁)
    (g' : ItoIntegral ht Q σ K B S₂) (hQ : Wiener T σ Q) (hσ : 0 < σ)
    (hR : 0 ≤ R) (hK : 0 ≤ K) : S₁ =ᵐ[Q] S₂ := by
  have he := (g.sub g').isometry hQ hσ (add_nonneg hR hK)
  rw [← variance_norm (g.lp.sub g'.lp),g.lp.toLp_sub g'.lp] at he
  simp only [sub_self,Pi.zero_apply,action_zero,zero_div,integral_zero,sq_eq_zero_iff,
    norm_eq_zero,sub_eq_zero] at he
  exact g.lp.coeFn_toLp.symm.trans (he.symm ▸ g'.lp.coeFn_toLp)

end Kawasaki.Energy

