import Kawasaki.RowComparison

/-! Quantitative moment comparison at criticality, in every degree.
The error is uniform on real centered rows of mass at most one. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}
variable {B D r : ℝ}

def discrepancy (P : Measure (State N)) (K : Kac (Grid N)) (δ Q : ℝ) (p : ℕ)
    (u : Grid N → ℝ) := rowMoment P K δ p u - normalPower p (covariance K Q 1 u)

def momentCost (B c D r : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2*potentialCost c B
  | p+2 => 2*(recursionCost B D r p + 2*pairs p*momentCost B c D r p)*potentialCost c B

theorem momentCost_pos (hB : 0 < B) (hc : 0 < c) (hD : 0 < D) (r : ℝ) (p : ℕ) :
    0 < momentCost B c D r p := by
  have := potentialCost_pos hc hB
  induction p using Nat.twoStepInduction with
  | zero => exact one_pos
  | one => rw [momentCost]; positivity
  | more p ih _ =>
    have := recursionCost_pos hB hD r p
    have := pairs_pos p
    rw [momentCost]; positivity

theorem discrepancy_zero (P : Measure (State N)) [IsProbabilityMeasure P]
    (K : Kac (Grid N)) (δ Q : ℝ) (p : ℕ) : discrepancy P K δ Q p 0 = 0 := by
  rw [discrepancy,zero_row,zero_covariance,normalPower_zero,sub_self]

variable (a : Critical K β Q δ m c B D r C) (h : Rough K β Q δ m B D r P)
include h

theorem Rough.discrepancy_cont (p : ℕ) : Continuous (discrepancy P K δ Q p) :=
  (h.moment_cont (φ := fun z => z^p) (by fun_prop)).sub
    ((normalPower_cont p).comp (covariance_cont _ _ _))

include a

theorem Rough.step (he : ∀ u ∈ ball N, |discrepancy P K δ Q p u| ≤ T) (ht : 0 ≤ T) :
    Controlled K Q (recursionCost B D r p * δ * width N^(p+2) + 2*pairs p*T)
      (discrepancy P K δ Q (p+2)) := by
  intro u hu
  obtain ⟨v,hv,hv'⟩ := Rough.recursion a h hu p
  have hd := hv.sub ((normalPower_deriv p _).comp 0 (covariance_deriv a.invariant a.stable hu.1))
  rw [direction_zero] at hd
  refine ⟨_,hd,?_⟩
  let E := energy (K.apply u)
  have hE : 0 ≤ E := energy_nonneg _
  have hp := pairs_pos p
  rw [show v - pairs p * normalPower p (covariance K Q 1 u) * (-2*E) =
    v + 2*pairs p*E*rowMoment P K δ p u - 2*pairs p*E*discrepancy P K δ Q p u by
      unfold discrepancy; ring,add_mul]
  apply (abs_sub _ _).trans
  apply add_le_add hv'
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*pairs p*E),mul_right_comm (2*pairs p)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (he u hu) (by positivity)) (weight_energy K u)
    hE (by positivity)

theorem Rough.gaussian_moments (p : ℕ) :
    ∀ u ∈ ball N, |discrepancy P K δ Q p u| ≤ momentCost B c D r p*δ*width N^(p+1) := by
  have hw := width_one N
  have hw' := zero_lt_one.trans_le hw
  have hd := a.hd
  have ha := potentialCost_pos a.pos a.hB
  induction p using Nat.twoStepInduction with
  | zero =>
    intro u _
    simp only [discrepancy,rowMoment,moment,pow_zero,integral_const,probReal_univ,
      one_smul,normalPower,sub_self,abs_zero,momentCost]
    positivity
  | one =>
    intro u hu
    have he : Controlled K Q δ (discrepancy P K δ Q 1) := by
      intro v hv
      refine ⟨0,?_,(abs_zero.trans_le (mul_nonneg hd.le (weight_nonneg K v)))⟩
      simp only [discrepancy,normalPower,sub_zero]
      exact Rough.first_deriv a h hv
    have hs := a.compare_abs hd (h.discrepancy_cont 1) (discrepancy_zero _ _ _ _ _) he hu
    rw [momentCost,show (1:ℕ)+1 = 2 by rfl]
    linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hw (by decide : (2:ℕ) ≠ 0))
      (by positivity : 0 ≤ 2*δ*potentialCost c B)]
  | more p ih _ =>
    intro u hu
    have hm := momentCost_pos a.hB a.pos a.hD r p
    have hr := recursionCost_pos a.hB a.hD r p
    have hp := pairs_pos p
    have he := Rough.step a h ih (by positivity)
    have hs := a.compare_abs (by positivity :
        0 < recursionCost B D r p * δ * width N^(p+2) +
          2*pairs p*(momentCost B c D r p*δ*width N^(p+1)))
      (h.discrepancy_cont _) (discrepancy_zero _ _ _ _ _) he hu
    apply hs.trans
    rw [momentCost,pow_succ (width N) (p+2)]
    have hx := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by omega : p+1 ≤ p+2))
      (by positivity : 0 ≤ 4*pairs p*momentCost B c D r p*δ*potentialCost c B*width N)
    linarith

end Kawasaki.Auxiliary
