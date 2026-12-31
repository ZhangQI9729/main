import Kawasaki.EnergyBandRemainder

/-! A Galerkin difference bound up to any time controlled by the enhanced projection on that prefix. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}

def localizedCost (C ν A χ M T L B : ℝ) :=
  let G := gradEnvelope C ν A χ M B T L (embeddingCost*B)
  √(exp (differenceFactor C ν A χ (sharpCap M B)*(T+(G+G))))

theorem localizedCost_pos (C ν A χ M T L B : ℝ) : 0 < localizedCost C ν A χ M T L B :=
  sqrt_pos.mpr (exp_pos _)

theorem ProjectedShift.local_lipschitz
    (hx : ProjectedShift ht ρ D M ν A χ n p Z (X-diskPath n Z))
    (hy : ProjectedShift ht ρ D M ν A χ n q Z (Y-diskPath n Z))
    (H : Cutoff ρ) (hd : Dual ρ C) (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ)
    (s : Window T) (hu : ∀ j t, t ≤ s → ‖sharpPowers H D n Z j t‖ ≤ B)
    (hp : ‖p‖ ≤ L) (hq : ‖q‖ ≤ L) :
    dist (X s) (Y s) ≤ localizedCost C ν A χ M T L B * dist p q := by
  let b := s.property.2
  let r : Window s.val := ⟨s,s.property.1,le_rfl⟩
  have h (j) (u : Window s.val) :
      ‖sharpPowers H D n (shorten b Z) j u‖ ≤ B := hu j (includeTime b u) u.property.2
  have hx' := hx.shorten_to s.property.1 b
  have hy' := hy.shorten_to s.property.1 b
  have hv := hx'.lipschitz hy' H hd hn hν hc.le h r
  have hu' := (le_add_of_nonneg_right (mul_nonneg hν.le (gradTime_nn _ _ _))).trans hv
  have he : shorten b (X - diskPath n Z) r - shorten b (Y - diskPath n Z) r = X s - Y s :=
    sub_sub_sub_cancel_right _ _ _
  rw [he,diskPhase_sub] at hu'
  have hs := hu'.trans (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add b (add_le_add (hx'.local_gradient H hd hn hν hc h hp b)
      (hy'.local_gradient H hd hn hν hc h hq b))) (differenceFactor_pos hν _ _ _ _).le))
        (pow_le_pow_left₀ (norm_nonneg _) (diskPhase_norm n (p-q)) 2) (sq_nonneg _) (exp_pos _).le)
  rw [dist_eq_norm,dist_eq_norm]
  simpa only [localizedCost,Real.sqrt_mul (exp_pos _).le,Real.sqrt_sq (norm_nonneg _)] using
    Real.sqrt_le_sqrt hs

end Kawasaki.Energy

