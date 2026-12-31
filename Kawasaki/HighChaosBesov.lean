import Kawasaki.HighChaosBlock

/-! Summation in the negative Besov norm with r powers of the covariance error. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Chaos
variable {N m p r j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {g a b c : Grid N → ℝ}
    {A A' : Grid N → ι → ℝ} {M s : ℝ}

def besovGain (s : ℝ) (p r J : ℕ) :=
  sampleCost p J * ∑' j, dyadicWeight (-s*(2*p:ℕ)+(2*r+2)) j

theorem besovGain_pos (h : 2*r+2 < s*(2*p:ℕ)) (J : ℕ) : 0 < besovGain s p r J :=
  mul_pos (sampleCost_pos _ _) (weight_tsum_pos (by linarith))

theorem Compatible.high_besov (h : Compatible u A A' a b c W D)
    (hu : ∀ i, 0 ≤ u i) (M : ℝ) (hp : 0 < p) (hr : r ≤ p) (hm : m ≤ 4)
    (H : Cutoff ρ) (hJ : SamplingAt J) (hs : 2*r+2 < s*(2*p:ℕ)) :
    (∫ z, ‖extendField H (-s) (sampledPower u A M m z - sampledPower u A' M m z)‖^(2*p)
      ∂normalProduct u) ≤ besovGain s p r J * pointGain M m p r W D := by
  let F z := sampledPower u A M m z - sampledPower u A' M m z
  have hf : Measurable F := ((sampled_cont u A M m).sub (sampled_cont u A' M m)).measurable
  let Z (j : ℕ) (z : ι → ℝ) := dyadicWeight (-s) j ^ (2*p) * ‖Chaos.tile ρ j (F z)‖^(2*p)
  let S := range (gridTop N+7)
  have hi (j : ℕ) (_ : j ∈ S) : Integrable (Z j) (normalProduct u) :=
    (h.tile hu M hp hr hm H hJ j).1.const_mul _
  have hl := integrable_finset_sum _ hi
  have he (z : ι → ℝ) : ‖extendField H (-s) (F z)‖^(2*p) ≤ ∑ j ∈ S, Z j z := by
    simpa only [Refresh.piece,div_one] using Refresh.little_sum H s 1 (F z) (2*p)
  have hL : Integrable (fun z => ‖extendField H (-s) (F z)‖^(2*p)) (normalProduct u) :=
    hl.mono' (((ext_cont H (-s) N).norm.measurable.comp hf).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖extendField H (-s) (F z)‖^(2*p))]
        exact he z)
  refine (integral_mono hL hl he).trans ?_
  rw [integral_finset_sum _ hi,besovGain]
  have ht := (weight_summable (show -s*(2*p:ℕ)+(2*r+2) < 0 by linarith)).sum_le_tsum S
    (fun _ _ => (weight_pos _ _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (sampleCost_pos p J).le) (pointGain_nonneg M m p r W h.small))
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro j _
  unfold Z
  rw [integral_const_mul,weight_add,← weight_power,Real.rpow_natCast]
  apply (mul_le_mul_of_nonneg_left (h.tile hu M hp hr hm H hJ j).2
    (pow_nonneg (weight_pos _ _).le _)).trans_eq
  ring


end Kawasaki.Chaos

