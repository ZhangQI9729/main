import Kawasaki.EnergySharpLocalizer

/-! Continuity of the Galerkin cutoff and dependence of its one-sided derivatives on the direction. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}
variable {k : Frequency} {j m : ℕ} {U : Spectrum}
open Wick
variable {γ : ℝ} {u : ℝ} {R : ProductRule (1/2) roughOrder C}
variable {r₀ : ℝ} {S : Set ℝ}


theorem centeredPath_continuous : Continuous (centeredPath (T := T)) :=
  ContinuousMap.continuous_postcomp ⟨_,spectrum_cont 0⟩

theorem sharpOrder_continuous (H : Cutoff ρ) (D : ℝ) (n : ℕ) (m : ℕ) :
    Continuous (fun Z : Trajectory T => sharpOrder H D n Z m) :=
  (pathPower_cont H roughOrder D m true n).comp centeredPath_continuous

theorem sharpPowers_continuous (H : Cutoff ρ) (D : ℝ) (n : ℕ) :
    Continuous (sharpPowers (T := T) H D n) :=
  continuous_pi fun j => sharpOrder_continuous H D n (j.val+1)

theorem projectedModes_continuous (H : Cutoff ρ) (K : ℝ) (n : ℕ) :
    Continuous (projectedModes (T := T) H K n) :=
  (pathPower_cont H K 0 1 true n).comp centeredPath_continuous

theorem sharpLocalizer_continuous (H : Cutoff ρ) (D r₀ : ℝ) (n : ℕ) :
    Continuous (sharpLocalizer (T := T) H D r₀ n) :=
  (localizer_smooth r₀).continuous.comp (sharpPowers_continuous H D n).norm

theorem sharpDifferential_continuous (H : Cutoff ρ) (R : ProductRule (1/2) roughOrder C)
    (D : ℝ) (n : ℕ) (Z : Trajectory T) :
    Continuous (sharpDifferential H R D n Z) := by
  apply continuous_pi
  intro j
  have h := (factorPath_cont H R 1).comp ((projectedModes_continuous (T := T) H (1/2) n).prodMk
    (continuous_const (y := sharpOrder H D n Z j.val)))
  simpa only [Function.comp_def,sharpDifferential] using h.const_smul (j.val+1)

theorem sharpDirection_continuous (hr : 0 < r₀) (hS : S = Ioi 0 ∨ S = Iio 0)
    (H : Cutoff ρ) (D : ℝ) (n : ℕ) (Z : Trajectory T) :
    Continuous (sharpDirection S H D r₀ n Z) :=
  (localDirection_cont hr _ hS).comp (sharpDifferential_continuous H sharpRule D n Z)

end Kawasaki.Energy

