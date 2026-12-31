import Kawasaki.EnergyFirstHit

/-! Global pathwise existence for sharp spectral Galerkin solutions, without a stopping or reference-solution assumption on the shifted equation. -/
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

theorem projected_exists (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n)
    (hν : 0 < ν) (hc : 0 < χ) (D M A : ℝ) (p : Phase) (Z : Trajectory T) :
    ∃! X, ProjectedShift ht ρ D M ν A χ n p Z X := by
  obtain ⟨C,hd⟩ := dual_exists H
  let U := ‖sharpPowers H D n Z‖
  let K := energyFactor C ν A χ (sharpCap M U) T
  let q := diskPhase n p - diskPath n Z ⟨0,le_rfl,ht⟩
  let B := K*(1+‖q‖^2)
  let R := ‖q‖ + √B + 1
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨X,h₀,hx⟩ := projected_stopped ht H hn D M ν A χ p Z hR.le
  have hh : ∀ t, ‖X t‖ ≤ R := by
    refine no_exit ht ?_ ?_
    · rw [h₀]
      change ‖q‖ < ‖q‖ + √B + 1
      linarith [sqrt_nonneg B]
    intro t hr
    have h := hx t hr
    have hu (j) (s : Window t) : ‖sharpPowers H D n (shorten t.property.2 Z) j s‖ ≤ U :=
      ((sharpPowers H D n Z j).norm_coe_le_norm (includeTime t.property.2 s)).trans
        (norm_le_pi_norm (sharpPowers H D n Z) j)
    have he := h.uniform H hd hn hν hc hu t.property.2
    have ha : shorten t.property.2 X ⟨0,le_rfl,t.property.1⟩ = q := h₀
    rw [ha] at he
    have hb : ‖shorten t.property.2 X‖^2 ≤ B :=
      (le_add_of_nonneg_right (gradTime_nn _ _ _)).trans
        ((le_add_of_nonneg_right (fourthTime_nn _ _ _ _)).trans he)
    have hy : ‖X t‖ ≤ √B :=
      ((shorten t.property.2 X).norm_coe_le_norm ⟨t,t.property.1,le_rfl⟩).trans
        (le_sqrt_of_sq_le hb)
    unfold R
    linarith [norm_nonneg q]
  have hs : ProjectedShift ht ρ D M ν A χ n p Z X :=
    hx ⟨T,ht,le_rfl⟩ (fun t _ => hh t)
  exact ⟨X,hs,fun _ hy => hy.unique hs H hn hν hc.le⟩

theorem LinearReference.galerkin_exists (hz : LinearReference ht H M ν w Z)
    (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ) (D A : ℝ) (p : Phase) :
    ∃! X, Galerkin ht ρ D M ν A χ n p w X := by
  obtain ⟨Y,hy,hu⟩ := projected_exists ht H hn hν hc D M A p Z
  refine ⟨Y + diskPath n Z,(hz.galerkin_iff hn D A χ p Y).mpr hy,fun X hx => ?_⟩
  exact sub_eq_iff_eq_add.mp (hu _ (hx.shift hz hn))

end Kawasaki.Energy

