import Kawasaki.EnergyGalerkinControl
import Kawasaki.EnergyGalerkinLipschitz

/-! Bound the initial remainder by the first member of the localized enhanced noise. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}

def embeddingCost := √(8*sobCost (-1) roughOrder)

theorem first_sharp (H : Cutoff ρ) (D : ℝ) (n : ℕ) (Z : Trajectory T) (s : Window T) :
    loc (sharpPowers H D n Z 0 s) = diskPhase n (Z s) := by
  change state (coeff H roughOrder (Chaos.power H roughOrder D 1 true n (spectrum 0 (Z s)))) = _
  rw [Chaos.power_coeff,Chaos.wickPoly,hermiteT,sharp_fourier,state_spectrum]

theorem first_bound (H : Cutoff ρ) (D : ℝ) (n : ℕ) (Z : Trajectory T) (s : Window T) :
    ‖diskPhase n (Z s)‖ ≤ embeddingCost * ‖sharpPowers H D n Z 0 s‖ := by
  have hs : -1 < roughOrder := by norm_num [roughOrder]
  have hz : place H roughOrder 0 = 0 := by
    simpa using place_sub (H := H) hs 0 0
  have he := place_lip H hs (sharpPowers H D n Z 0 s) 0
  rw [hz,sub_zero,sub_zero,← loc,first_sharp] at he
  exact he

theorem ProjectedShift.local_gradient
    (hx : ProjectedShift ht ρ D M ν A χ n p Z X)
    (H : Cutoff ρ) (hd : Dual ρ C) (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ)
    (hu : ∀ j s, ‖sharpPowers H D n Z j s‖ ≤ B) (hp : ‖p‖ ≤ L) (hT : T ≤ K) :
    gradTime ht X T ≤ gradEnvelope C ν A χ M B K L (embeddingCost*B) := by
  let s : Window T := ⟨0,le_rfl,ht⟩
  have hz := (first_bound H D n Z s).trans (mul_le_mul_of_nonneg_left
    (hu 0 s) (show 0 ≤ embeddingCost by unfold embeddingCost; positivity))
  have hx0 : ‖X s‖ ≤ L+embeddingCost*B := by
    change ‖X ⟨0,le_rfl,ht⟩‖ ≤ _
    rw [hx.start]
    exact (norm_sub_le _ _).trans (add_le_add ((diskPhase_norm _ _).trans hp) hz)
  refine (le_add_of_nonneg_left (sq_nonneg ‖X‖)).trans ?_
  refine (le_add_of_nonneg_right (fourthTime_nn ht ρ X T)).trans ?_
  exact (hx.uniform H hd hn hν hc hu hT).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hx0 2))
      (energyFactor_pos (ht.trans hT) hν hc _ _ _).le)

end Kawasaki.Energy

