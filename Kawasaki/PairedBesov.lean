import Kawasaki.PointBesov

/-! Difference of sampled powers converges in all prescribed Besov
moments as soon as the covariance change dominates the logarithmic losses. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Chaos
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {g a b c : Grid N → ℝ}
    {A A' : Grid N → ι → ℝ} {M s : ℝ}

theorem sampled_cont (u : ι → ℝ) (A : Grid N → ι → ℝ) (M : ℝ) (m : ℕ) :
    Continuous (sampledPower u A M m) := by
  have h (v : ℝ) (n : ℕ) : Continuous (fun x => H n x v) := by
    induction n using Nat.twoStepInduction with
    | zero => exact continuous_const
    | one => exact continuous_id
    | more n hi hj => exact (continuous_id.mul hj).sub (continuous_const.mul hi)
  exact continuous_pi fun i => (h _ _).comp (continuous_const.add (by unfold lin; fun_prop))

theorem sampled_lp (hu : ∀ i, 0 ≤ u i) (A : Grid N → ι → ℝ) (M : ℝ) (m : ℕ) (x : Grid N) :
    AllLp (normalProduct u) (fun z => sampledPower u A M m z x) :=
  ((AllLp.const _).add (lin_lp hu _)).hermite _ _

def pointCost (M : ℝ) (m p : ℕ) (W D : ℝ) :=
  (loss M m W * (p:ℝ)^4)^p * (D * 25)

theorem pointCost_nonneg (M : ℝ) (m p : ℕ) (W : ℝ) (hD : 0 ≤ D) :
    0 ≤ pointCost M m p W D := by
  have := loss_nonneg M m W
  unfold pointCost; positivity

theorem Compatible.point (h : Compatible u A A' a b c W D)
    (hu : ∀ i, 0 ≤ u i) (M : ℝ) (hp : 0 < p) (hm : m ≤ 4) (H : Cutoff ρ) :
    PointBound (normalProduct u) ρ
      (fun z => sampledPower u A M m z - sampledPower u A' M m z) p (pointCost M m p W D) := by
  intro j v r hr
  constructor
  · exact ((AllLp.finset _ fun i _ => (AllLp.const _).mul
      ((sampled_lp hu A M m i).sub (sampled_lp hu A' M m i))).npow _).integrable
  apply (h.moment hu M hp hm (row_intensity (Refresh.mult_bound H hr v))
    (row_budget H hr v N j)).trans
  rw [mul_pow,pointCost,mul_assoc _ (D*25),mul_assoc D]
  have hD := h.small
  have hh := weight_pos 2 j
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (mul_nonneg (loss_nonneg _ _ _)
    (by positivity)) _)
  exact (pow_le_of_le_one (by positivity) (min_le_left _ _) hp.ne').trans (min_le_right _ _)

theorem Compatible.besov (h : Compatible u A A' a b c W D)
    (hu : ∀ i, 0 ≤ u i) (M : ℝ) (hp : 0 < p) (hm : m ≤ 4)
    (H : Cutoff ρ) (hJ : SamplingAt J) (hs : 4 < s*(2*p:ℕ)) :
    (∫ z, ‖extendField H (-s) (sampledPower u A M m z - sampledPower u A' M m z)‖^(2*p)
      ∂normalProduct u) ≤ besovCost s p J * pointCost M m p W D :=
  ((h.point hu M hp hm H).besov H
    ((sampled_cont u A M m).sub (sampled_cont u A' M m)).measurable hJ hp
    (pointCost_nonneg _ _ _ _ h.small) hs).2

end Kawasaki.Chaos
