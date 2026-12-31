import Kawasaki.RowPotential

/-! Bound a continuous row functional by its derivative along
the dissipative direction, with no inverse covariance required. -/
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
variable {F : (Grid N → ℝ) → ℝ} {A : ℝ}

def Controlled (K : Kac (Grid N)) (Q A : ℝ) (F : (Grid N → ℝ) → ℝ) :=
  ∀ u ∈ ball N, ∃ d, HasDerivAt (fun t => F (direction u (relax K Q 1 u) t)) d 0 ∧
    |d| ≤ A*rowWeight K u

variable (a : Scale K β 1 Q δ m c B)
include a

theorem Scale.compare_le (hA : 0 < A) (hc : Continuous F) (hz : F 0 = 0)
    (hd : Controlled K Q A F) (hu : u ∈ ball N) :
    F u ≤ 2*A*potentialCost c B*width N := by
  let G (v : Grid N → ℝ) := F v - 2*A*potential K Q c v
  have hg : Continuous G := hc.sub (continuous_const.mul (potential_cont K Q c))
  have hs : G u ≤ G 0 := by
    apply (ball_domain K a.hQ).maximum hg _ hu
    intro v hv hn
    obtain ⟨d,he,hv'⟩ := hd v hv
    obtain ⟨d',hl,hf⟩ := a.potential_deriv hv
    refine ⟨_,?_,he.sub (hf.const_mul (2*A))⟩
    linarith [(abs_le.mp hv').1,mul_le_mul_of_nonneg_left hl hA.le,mul_pos hA (weight_pos K hn)]
  simp only [G,hz,potential_zero,mul_zero,sub_zero] at hs
  linarith [mul_le_mul_of_nonneg_left (a.potential_bound hu) (by positivity : 0 ≤ 2*A)]

theorem Scale.compare_abs (hA : 0 < A) (hc : Continuous F) (hz : F 0 = 0)
    (hd : Controlled K Q A F) (hu : u ∈ ball N) :
    |F u| ≤ 2*A*potentialCost c B*width N := by
  apply abs_le.mpr
  refine ⟨neg_le.mp ?_,a.compare_le hA hc hz hd hu⟩
  apply a.compare_le hA hc.neg (by simp [hz]) _ hu
  intro v hv
  obtain ⟨d,he,hl⟩ := hd v hv
  exact ⟨-d,he.neg,(abs_neg d).trans_le hl⟩

end Kawasaki.Auxiliary
