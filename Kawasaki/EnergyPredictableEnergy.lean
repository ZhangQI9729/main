import Kawasaki.EnergyPredictableApprox

/-! Time-integrated convergence of the control and of its energy for each individual realization. -/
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


theorem action_limit {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    {x : ι → ℝ → Phase} {y : ℝ → Phase}
    (hx : ∀ n, MemLp (x n) 2 (timeLaw T)) (hb : ∀ n t, ‖x n t‖ ≤ R)
    (hl : ∀ᵐ t ∂timeLaw T, Tendsto (fun n => x n t) L (𝓝 (y t))) :
    Tendsto (fun n => action T (x n)) L (𝓝 (action T y)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => R^2)
  · exact Eventually.of_forall fun n => (action_int (hx n)).aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb n t) _
  · exact integrable_const _
  exact hl.mono fun _ h => h.norm.pow _

theorem action_pair_limit {x : ℕ → ℝ → Phase} {y : ℝ → Phase}
    (hx : ∀ n, MemLp (x n) 2 (timeLaw T)) (hb : ∀ n t, ‖x n t‖ ≤ R)
    (hl : ∀ᵐ t ∂timeLaw T, Tendsto (fun n => x n t) atTop (𝓝 (y t))) :
    Tendsto (fun n : ℕ × ℕ => action T (x n.1 - x n.2)) atTop (𝓝 0) := by
  rw [← action_zero T]
  apply action_limit (R := R+R) (fun _ => (hx _).sub (hx _))
  · intro n t
    exact (norm_sub_le _ _).trans (add_le_add (hb _ _) (hb _ _))
  filter_upwards [hl] with t ht'
  rw [← prod_atTop_atTop_eq]
  simpa only [Pi.sub_apply,Pi.zero_apply,sub_self,Function.comp_apply] using
    (ht'.comp tendsto_fst).sub (ht'.comp tendsto_snd)

theorem action_distance_limit {x : ℕ → ℝ → Phase} {y : ℝ → Phase}
    (hx : ∀ n, MemLp (x n) 2 (timeLaw T)) (hb : ∀ n t, ‖x n t‖ ≤ R)
    (hy : MemLp y 2 (timeLaw T)) (he : ∀ t, ‖y t‖ ≤ R)
    (hl : ∀ᵐ t ∂timeLaw T, Tendsto (fun n => x n t) atTop (𝓝 (y t))) :
    Tendsto (fun n => action T (x n-y)) atTop (𝓝 0) := by
  rw [← action_zero T]
  apply action_limit (R := R+R) (fun _ => (hx _).sub hy)
  · intro n t
    exact (norm_sub_le _ _).trans (add_le_add (hb _ _) (he _))
  filter_upwards [hl] with t ht'
  simpa only [Pi.sub_apply,Pi.zero_apply,sub_self] using ht'.sub_const (y t)

end Kawasaki.Energy

