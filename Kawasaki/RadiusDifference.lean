import Kawasaki.RadiusGrowth

/-! A fixed pair of cutoffs defines a continuous map of polynomial growth on the minus-one space. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

variable {b : Bool} {r : ℕ → ℝ}

theorem radius_growth (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (b : Bool) (R : ℝ) :
    ∃ B ≥ (0:ℝ), ∀ x, ‖Wick.radiusCut H s D m b R x‖ ≤ B * (1+‖x‖)^m := by
  obtain ⟨_,hc,he⟩ := cut_growth H b R
  obtain ⟨B,hB,hb⟩ := hermite_growth hc he m (varianceAt ρ D b R)
  let S := freqBox (m*⌈2*R⌉₊)
  refine ⟨∑ k ∈ S, B * ‖monomial H (-s) k‖,
    sum_nonneg fun _ _ => mul_nonneg hB (norm_nonneg _),fun x => ?_⟩
  rw [Wick.radiusCut,powerAt,encode,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_smul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((fourierT_le _ _).trans (hb x)) (norm_nonneg _)

theorem radius_difference (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (b b' : Bool) (R L : ℝ) :
    let f := Wick.radiusCut H s D m b R - Wick.radiusCut H s D m b' L
    Continuous f ∧ ∃ B ≥ (0:ℝ), ∀ x, ‖f x‖ ≤ B * (1+‖x‖)^m := by
  have he (c y) : Continuous (Wick.radiusCut H s D m c y) :=
    (powerAt_cont _ _ _ _ _ _).comp (continuous_pi (coeff_cont H _))
  obtain ⟨A,ha,hA⟩ := radius_growth H s D m b R
  obtain ⟨B,hb,hB⟩ := radius_growth H s D m b' L
  refine ⟨(he _ _).sub (he _ _),A+B,add_nonneg ha hb,fun x => ?_⟩
  rw [Pi.sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hA _) (hB _))

end Chaos

end Kawasaki

