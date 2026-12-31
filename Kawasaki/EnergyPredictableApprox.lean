import Kawasaki.EnergyPredictableProcess

/-! Convergence of sparse dyadic left-endpoint approximations at every point of left continuity. -/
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


theorem PredictableControl.sequence (g : PredictableControl Q R B) (ht : 0 ≤ T)
    (hR : 0 < R) (σ : ℝ) :
    ∃ (f : ℕ → Noise T → ℝ → Phase) (V : ℕ → Noise T → ℝ),
      (∀ n, DyadicIto Q σ R n ⟨0,le_rfl,ht⟩ ⟨T,ht,le_rfl⟩ (f n) (V n)) ∧
      ∀ w, ∀ᵐ t ∂timeLaw T, Tendsto (fun n => f n w t) atTop (𝓝 (B w t)) := by
  have hl : (⟨0,le_rfl,ht⟩ : Window T) ≤ ⟨T,ht,le_rfl⟩ := ht
  choose f V hf hh using fun n => g.approximate hR σ n n hl
  refine ⟨f,V,hf,fun w => ?_⟩
  filter_upwards [g.left w,ae_restrict_mem measurableSet_Ioc] with t hc ht'
  choose r hr he hb using fun n => hh n w t ht'
  have hr' : Tendsto r atTop (𝓝 t) := by
    have hk : Tendsto (fun n : ℕ => (T-0)*((1:ℝ)/2)^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)).const_mul (T-0)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg
          (sub_nonneg.mpr (hr n).2)]; exact he n) hk)
  have hu := hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hr',Eventually.of_forall fun n => (hr n).2⟩)
  have hv : Tendsto (fun n => f n w t - B w (r n)) atTop (𝓝 0) :=
    squeeze_zero_norm hb (by simpa using mesh_limit.const_mul 2)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hv.add hu

end Kawasaki.Energy

