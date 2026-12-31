import Kawasaki.WalkExpansion

/-! Both identities of (tensor), with the explicit modular sum, DFT normalization and filter product. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {B D r a : ℝ} {u v : Grid N → ℝ}
open scoped ComplexConjugate
variable {q J : ℝ} {ρ : Plane → ℝ} {ψ φ : Frequency → ℝ} {x y : Grid N}
    {U V : Grid N → Grid N → ℝ}
variable (k : Scale K β θ Q δ m c B)
include k

theorem Scale.tensor (T : ℝ) (f : Grid N → ℝ) (j : ℕ) (q : ℝ) :
    Nested.mixed (upsilon N Q T) q (rowFamily K Q θ δ pointRow T) (Nested.flat j) f ^ 2 =
      (4/auxFloor)^j * (Fintype.card (Grid N) : ℝ)^2 *
      ∑ z : Fin j → Grid N, ‖hat f (centered (∑ i, z i))‖^2 *
          ∏ i, K.auxVariance Q θ (centered (z i)) := by
  rw [k.tensor_single (point_mult N),walk_pair_expansion]
  simp only [Pi.one_apply,prod_const_one,_root_.one_mul,intensity_folded,mul_assoc,mul_sum]

theorem Scale.tensor_difference (H : Cutoff ρ) (J T : ℝ) (f : Grid N → ℝ) (j : ℕ) (q : ℝ) :
    Nested.mixed (upsilon N Q T) q
        (rowFamily K Q θ δ (pairRows pointRow (cutRow ρ J)) T)
        (Nested.flat j) (signed f) ^ 2 =
      (4/auxFloor)^j * (Fintype.card (Grid N) : ℝ)^2 *
      ∑ z : Fin j → Grid N, ‖hat f (centered (∑ i, z i))‖^2 *
          (1-∏ i, cutSymbol ρ J (centered (z i)))^2 *
          ∏ i, K.auxVariance Q θ (centered (z i)) := by
  rw [k.tensor_pair (point_mult N) (cut_mult N H J),walk_two_difference]
  simp only [Pi.one_apply,prod_const_one,intensity_folded,mul_assoc,mul_sum]

end Kawasaki.Auxiliary

