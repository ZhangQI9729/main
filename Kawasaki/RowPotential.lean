import Kawasaki.GaussPolynomial

/-! The logarithmic energy term absorbs the defect coming from the
rank-one part of the exchange bracket. -/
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

def potential (K : Kac (Grid N)) (Q c : ℝ) (u : Grid N → ℝ) :=
  covariance K Q 1 u + log (1+energy u)/c

def potentialCost (c B : ℝ) := B + 3/c

theorem potentialCost_pos (hc : 0 < c) (hB : 0 < B) : 0 < potentialCost c B := by
  unfold potentialCost; positivity

theorem potential_cont (K : Kac (Grid N)) (Q c : ℝ) :
    Continuous (potential K Q c) :=
  (covariance_cont _ _ _).add (((continuous_const.add (energy_cont N)).log
    (fun u => (add_pos_of_pos_of_nonneg one_pos (energy_nonneg u)).ne')).div_const _)

theorem potential_zero (K : Kac (Grid N)) (Q c : ℝ) : potential K Q c 0 = 0 := by
  simp [potential,zero_energy,zero_covariance]

theorem energy_log (hu : u ∈ ball N) : log (1+energy u) ≤ 3*width N := by
  have hn : (1:ℝ) ≤ Fintype.card (Grid N) := by exact_mod_cast Fintype.card_pos
  have he := band_energy (ball_band hu)
  have hh := add_pos_of_pos_of_nonneg one_pos (energy_nonneg u)
  apply (log_le_log hh (show 1+energy u ≤ 2*Fintype.card (Grid N) by linarith)).trans
  rw [log_mul (by norm_num) (by positivity),width_log,width]
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),
    abs_nonneg (log (mesh N))]

theorem mass_ratio (hu : u ∈ ball N) :
    mass u^2 ≤ 2*energy u / (1+energy u) := by
  rw [le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos (energy_nonneg u))]
  have he := pow_le_one₀ (mass_pos u) hu.2 (n := 2)
  linarith [mass_sq u,mul_le_mul_of_nonneg_right he (energy_nonneg u)]

variable (a : Scale K β 1 Q δ m c B)
include a

theorem Scale.potential_bound (hu : u ∈ ball N) :
    potential K Q c u ≤ potentialCost c B*width N := by
  rw [potential,potentialCost,add_mul,div_mul_eq_mul_div]
  exact add_le_add ((band_covariance a.stable (ball_band hu)).trans a.trace)
    (div_le_div_of_nonneg_right (energy_log hu) a.pos.le)

theorem Scale.potential_deriv (hu : u ∈ ball N) :
    ∃ d, d ≤ -rowWeight K u ∧
      HasDerivAt (fun t => potential K Q c (direction u (relax K Q 1 u) t)) d 0 := by
  have hc := a.pos
  have hp := add_pos_of_pos_of_nonneg one_pos (energy_nonneg u)
  have hh := (covariance_deriv a.invariant a.stable hu.1).add
    (((energy_deriv a.invariant Q 1 u).const_add 1).log (by
      rw [direction_zero]; exact hp.ne') |>.div_const c)
  rw [direction_zero] at hh
  refine ⟨_,?_,hh⟩
  have hl := decay_lower (K := K) (Q := Q) (θ := 1) (c := c) (fun i => a.gap (i := i)) hu.1
  have hs : -2*decayEnergy K Q 1 u / (1+energy u) / c ≤ -Auxiliary.mass u^2 := by
    rw [div_le_iff₀ hc,div_le_iff₀ hp]
    have ht := (le_div_iff₀ hp).mp (mass_ratio hu)
    linarith [mul_le_mul_of_nonneg_left ht hc.le]
  unfold rowWeight
  linarith [energy_nonneg (K.apply u)]

end Kawasaki.Auxiliary
