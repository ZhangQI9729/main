import Kawasaki.ForcingSobolev

/-! On each nonconstant frequency in a block the damping is at
least the band rate. The ratio of the forcing multiplier to that
rate gains two powers of the band frequency. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
open Refresh (hat hat_zero hat_add hat_scale hat_inv hat_sq hat_apply)
open scoped ComplexConjugate
variable {L : ℝ}

def bandRate (Q c : ℝ) (j : ℕ) := c/4 * min (((2:ℝ)^j)^2) Q

def bandCost (L B c : ℝ) := 4*(1+4*L*B)/c

def bandFactor (L B c : ℝ) (j : ℕ) := bandCost L B c * dyadicWeight (-2) j

theorem bandRate_pos (hQ : 0 < Q) (hc : 0 < c) (j : ℕ) : 0 < bandRate Q c j := by
  unfold bandRate; positivity

theorem bandCost_pos (hL : 0 < L) (hB : 0 < B) (hc : 0 < c) :
    0 < bandCost L B c := by unfold bandCost; positivity

theorem bandFactor_pos (hL : 0 < L) (hB : 0 < B) (hc : 0 < c) (j : ℕ) :
    0 < bandFactor L B c j :=
  mul_pos (bandCost_pos hL hB hc) (Kawasaki.weight_pos _ _)

theorem band_floor (H : Cutoff ρ) (hj : j ∈ gridLevels N) (hi : i ≠ 0)
    (he : gridBand ρ N j i ≠ 0) : ((2:ℝ)^j)^2 ≤ 4 * freqLen i^2 := by
  have hl : (2:ℝ)^j ≤ 2*freqLen i := by
    cases j with
    | zero => rw [pow_zero]; linarith [unit_frequency hi]
    | succ j => rw [pow_succ]; linarith [H.gridBand_lower hj he]
  exact (pow_le_pow_left₀ (by positivity) hl 2).trans_eq (by ring)

theorem Scale.band_estimates (a : Scale K β 1 Q δ m c B) (hs : Smoothing K Q L)
    (hL : 0 < L) (H : Cutoff ρ) (hj : j ∈ gridLevels N) (hi : InBox N i) (hi' : i ≠ 0)
    (he : gridBand ρ N j i ≠ 0) :
    bandRate Q c j ≤ K.auxDecay Q 1 i ∧
    |K.symbol (index N i)| ≤ bandRate Q c j * bandFactor L B c j := by
  have hf := band_floor H hj hi' he
  have hQ := a.hQ
  have hc := a.pos
  have hB := a.hB
  obtain ⟨hl,hu⟩ := a.decay i hi hi'
  constructor
  · apply le_trans _ hl
    rw [bandRate,div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ)<4)]
    rw [mul_assoc,rateWeight,min_mul_of_nonneg _ _ (by norm_num)]
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))
  · let k := K.symbol (index N i)
    have hh : ((2:ℝ)^j)^2 * |k| ≤ (1+4*L*B) * min (((2:ℝ)^j)^2) Q := by
      rw [mul_min_of_nonneg _ _ (by positivity)]
      apply le_min
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((K.symbol_le _).trans
          (le_add_of_nonneg_right (by positivity))) (by positivity)
      · have hx := (hs _ hi hi').trans (mul_le_mul_of_nonneg_left
          (hu.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le)) hL.le)
        unfold k
        linarith [mul_le_mul_of_nonneg_right hf (abs_nonneg (K.symbol (index N i)))]
    unfold k at hh
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2:ℝ)^j)^2)
    apply hh.trans_eq
    rw [bandRate,bandFactor,bandCost,weight_neg,weight_rpow,Real.rpow_two]
    field_simp

end Kawasaki.Auxiliary
