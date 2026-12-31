import Kawasaki.IntegratedPower

/-! Quantitative moment bound for an energy increment. Unlike the
field estimate no count of sampling points in a block is required. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos RealMode
variable {ρ : Plane → ℝ} {D M s a d ν A χ r q : ℝ} {N m p J l n : ℕ}

def realization (D M : ℝ) (m N : ℕ) (ψ : Frequency → ℝ) (x : box N → ℝ) :=
  evaluate (averageRow N) (sampledPower (weights N (freeVariance D)) (basis N ψ) M m x)

theorem realization_cont (D M : ℝ) (m N : ℕ) (ψ : Frequency → ℝ) :
    Continuous (realization D M m N ψ) := by
  unfold realization evaluate
  exact continuous_finset_sum _ fun i _ => continuous_const.mul
    ((continuous_apply i).comp (Chaos.sampled_cont _ _ _ _))

theorem realization_eq (H : Cutoff ρ) (hD : 0 < D) (M : ℝ)
    (hm : m ≤ 4) (hJ : 0 < J) (hn : 8*J ≤ N) (x : RealMode → ℝ) :
    sharpEnergy D m J (assemble M x) =
      realization D M m N (mask ρ true J) ((box N).restrict x) := by
  have ht : 2*m*J ≤ N := (Nat.mul_le_mul_right _ (by omega : 2*m ≤ 8)).trans hn
  apply Complex.ofReal_injective
  rw [← sharp_coeff H (-1) _ _ _ _ (assemble_real M x),exact_power H M _ hD true hJ
    (by omega : 2*J ≤ N) ht,extendField_fourier,extension_average]
  rfl

theorem energy_compare (H : Cutoff ρ) (M : ℝ) (hD : 0 < D) (hm : m ≤ 4)
    (hp : 0 < p) (hJ : 0 < J) (hj : J ≤ l) (hn : 8*l ≤ N) :
    (∫ z, (sharpEnergy D m l z - sharpEnergy D m J z)^(2*p) ∂reference M D) ≤
      (Chaos.loss M m (Chaos.massCost (scale D) N) * (p:ℝ)^4 * changeCost (scale D) J)^p := by
  have hu := free_model hD N
  have h := hu.compatible ((mask_pass H true (hJ.trans_le hj)).mono hj)
    (mask_pass H true hJ) hJ
  have ht := h.moment hu.nonnegative M hp hm average_unit (average_mass N)
  have h₀ := Chaos.loss_nonneg M m (Chaos.massCost (scale D) N)
  rw [mul_one] at ht
  refine le_trans ?_ (ht.trans (pow_le_pow_left₀
    (mul_nonneg (by positivity) (le_min zero_le_one h.small))
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) _))
  apply le_of_eq
  have hc := ((realization_cont D M m N (mask ρ true l)).sub
    (realization_cont D M m N (mask ρ true J))).pow (2*p)
  have hd := ((sharp_meas D m l).sub (sharp_meas D m J)).pow_const (2*p)
  rw [reference,integral_map (OU.assemble_meas M).aemeasurable hd.aestronglyMeasurable,
    ← (free_modes D N).map_eq]
  have he (z : box N → ℝ) :
      evaluate (averageRow N)
        (sampledPower (weights N (freeVariance D)) (basis N (mask ρ true l)) M m z -
          sampledPower (weights N (freeVariance D)) (basis N (mask ρ true J)) M m z) =
      realization D M m N (mask ρ true l) z - realization D M m N (mask ρ true J) z := by
    simp only [realization,evaluate,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  simp_rw [he,integral_map (free_modes D N).measurable.aemeasurable hc.aestronglyMeasurable,
    realization_eq H hD M hm (hJ.trans_le hj) hn,
    realization_eq H hD M hm hJ ((Nat.mul_le_mul_left _ hj).trans hn)]

end Kawasaki.Wick
