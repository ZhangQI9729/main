import Kawasaki.RowToTile

/-! Use any number r of covariance gains, at a cost of two spatial powers per gain. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Chaos
variable {N m p r j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {g a b c : Grid N → ℝ}
    {A A' : Grid N → ι → ℝ} {M s : ℝ}

def pointGain (M : ℝ) (m p r : ℕ) (W D : ℝ) :=
  (loss M m W * (p:ℝ)^4)^p * (D * 25)^r

theorem pointGain_nonneg (M : ℝ) (m p r : ℕ) (W : ℝ) (hD : 0 ≤ D) :
    0 ≤ pointGain M m p r W D := by
  have := loss_nonneg M m W
  unfold pointGain
  positivity

theorem Compatible.tile (h : Compatible u A A' a b c W D)
    (hu : ∀ i, 0 ≤ u i) (M : ℝ) (hp : 0 < p) (hr : r ≤ p) (hm : m ≤ 4)
    (H : Cutoff ρ) (hJ : SamplingAt J) (j : ℕ) :
    let F z := sampledPower u A M m z - sampledPower u A' M m z
    Integrable (fun z => ‖Chaos.tile ρ j (F z)‖^(2*p)) (normalProduct u) ∧
    (∫ z, ‖Chaos.tile ρ j (F z)‖^(2*p) ∂normalProduct u) ≤
      sampleCost p J * pointGain M m p r W D * dyadicWeight (2*r+2) j := by
  intro F
  rw [weight_add,← mul_assoc, mul_assoc (sampleCost _ _) (pointGain _ _ _ _ _ _)]
  have hh := weight_pos 2 j
  have hD := h.small
  refine row_to_tile ?_ H ((sampled_cont u A M m).sub (sampled_cont u A' M m)).measurable
    hJ hp (mul_nonneg (pointGain_nonneg _ _ _ _ _ hD) (weight_pos _ _).le)
  intro v q hq
  constructor
  · exact ((AllLp.finset _ fun i _ => (AllLp.const _).mul
      ((sampled_lp hu A M m i).sub (sampled_lp hu A' M m i))).npow _).integrable
  refine (h.moment hu M hp hm (row_intensity (Refresh.mult_bound H hq v))
    (row_budget H hq v N j)).trans ?_
  rw [mul_pow,pointGain,mul_assoc _ (_^r),← weight_power,Real.rpow_natCast,← mul_pow (D*25),
    mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (mul_nonneg (loss_nonneg _ _ _) (by positivity)) _)
  exact (pow_le_pow_of_le_one (by positivity) (min_le_left _ _) hr).trans
    (pow_le_pow_left₀ (by positivity) (min_le_right _ _) _)

end Kawasaki.Chaos

