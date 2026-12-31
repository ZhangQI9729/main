import Kawasaki.EnergyHeatEmbedding

/-! Uniform positive regularity for the noise variation in the finite-dimensional BEL formula. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}
open Finset
variable {k : Frequency} {j m : ℕ} {U : Spectrum}

def projectedModes (H : Cutoff ρ) (K : ℝ) (n : ℕ) (X : Trajectory T) :=
  Wick.pathPower H K 0 1 true n (centeredPath X)

theorem projectedModes_coeff (H : Cutoff ρ) (K : ℝ) (n : ℕ) (X : Trajectory T) (s : Window T) :
    coeff H K (projectedModes H K n X s) = spectrum 0 (diskPhase n (X s)) := by
  change coeff H K (Chaos.power H K 0 1 true n (spectrum 0 (X s))) = _
  rw [Chaos.power_coeff,Chaos.wickPoly,hermiteT,sharp_fourier]

theorem heatControl_half (ht : 0 ≤ T) (H : Cutoff ρ) (hν : 0 < ν)
    (hx : ∀ s, InBand n (X s)) :
    ‖projectedModes H (1/2) n (heatControl ht ν n X)‖ ≤
      halfCost * smoothingCost ν T * ‖X‖ := by
  have hc := halfCost_nn
  have hd : 0 ≤ smoothingCost ν T := by unfold smoothingCost; positivity
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  apply little_of_bound
  rw [projectedModes_coeff,(heatControl_band ht ν hx s).disk_eq]
  intro j
  refine ((heatControl_band ht ν hx s).half_bound H j).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (heatControl_high ht hν n X s) hc

theorem control_direction_bound (H : Cutoff ρ) (M A T L B : ℝ) (hν : 0 < ν) (hc : 0 < χ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {D n} {ht : 0 ≤ T} {Z : Trajectory T} {w : Noise T},
      ∀ hn : 0 < n, LinearReference ht H M ν w Z → ‖sharpPowers H D n Z‖ ≤ B →
        ∀ p q, ‖p‖ ≤ L →
          let J := initialDerivative ht H hn D M ν A χ p q w
          ‖J‖ ≤ K*‖q‖ ∧ ‖projectedModes H (1/2) n (heatControl ht ν n J)‖ ≤ K*‖q‖ := by
  obtain ⟨K,hK,h⟩ := stopped_derivative H M A T L B hν hc
  let C := halfCost * smoothingCost ν T
  refine ⟨max K (C*K),lt_of_lt_of_le hK (le_max_left _ _),?_⟩
  intro D n ht Z w hn hz hu p q hp J
  have hj : ‖J‖ ≤ K*‖q‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    exact fun s => h hn hz s (fun j t _ => ((sharpPowers H D n Z j).norm_coe_le_norm t).trans
      ((norm_le_pi_norm _ _).trans hu)) p q hp
  have hC : 0 ≤ C := by have := halfCost_nn; unfold C smoothingCost; positivity
  refine ⟨hj.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),?_⟩
  refine (heatControl_half ht H hν (initialDerivative_band ht H hn hν hc D M A p q hz.zero)).trans ?_
  exact (mul_le_mul_of_nonneg_left hj hC).trans (by rw [← mul_assoc]
                                                    exact mul_le_mul_of_nonneg_right
                                                      (le_max_right _ _) (norm_nonneg _))

end Kawasaki.Energy

