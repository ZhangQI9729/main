import Kawasaki.EnergyGalerkinBorel

/-! A uniform bound on the prefix Dirichlet integral on any bounded set of initial states. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}
variable {k : Frequency} {V : ℝ}

theorem diskPhase_sub (n : ℕ) (p q : Phase) :
    diskPhase n p - diskPhase n q = diskPhase n (p-q) := by
  apply lp.ext
  funext i
  by_cases hi : i ∈ cut n
  · rw [lp.coeFn_sub,Pi.sub_apply,diskPhase_keep hi,diskPhase_keep hi,diskPhase_keep hi,
      lp.coeFn_sub,Pi.sub_apply]
  exact (((diskPhase_band n p).sub (diskPhase_band n q)) i hi).trans
    ((diskPhase_band n (p-q)) i hi).symm

def gradEnvelope (C ν A χ M U T L V : ℝ) :=
  energyFactor C ν A χ (sharpCap M U) T * (1+(L+V)^2)

theorem ProjectedShift.gradient_bound (hx : ProjectedShift ht ρ D M ν A χ n p Z X)
    (H : Cutoff ρ) (hd : Dual ρ C) (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ)
    (hu : ∀ j s, ‖sharpPowers H D n Z j s‖ ≤ U) (hp : ‖p‖ ≤ L) (s : Window T) :
    gradTime ht X s ≤ gradEnvelope C ν A χ M U T L ‖Z‖ := by
  have hx0 : ‖X ⟨0,le_rfl,ht⟩‖ ≤ L+‖Z‖ := by
    rw [hx.start]
    exact (norm_sub_le _ _).trans (add_le_add ((diskPhase_norm _ _).trans hp)
      ((diskPhase_norm n _).trans (Z.norm_coe_le_norm _)))
  have hi := (band_energy ht H χ hn hx.band).2.1
  refine (accum_le hi (fun _ => tsum_nonneg (modeCost_nn _)) s.property.2).trans ?_
  refine (le_add_of_nonneg_left (sq_nonneg ‖X‖)).trans ?_
  refine (le_add_of_nonneg_right (fourthTime_nn ht ρ X T)).trans ?_
  exact (hx.uniform H hd hn hν hc hu le_rfl).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hx0 2))
      (energyFactor_pos ht hν hc _ _ _).le)

end Kawasaki.Energy

