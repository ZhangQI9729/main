import Kawasaki.EnergyProductScalar

/-! Polynomial translation of the full time path at a fixed Fourier radius. -/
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
open Wick
variable {γ : ℝ} {u : ℝ} {R : ProductRule (1/2) roughOrder C}


def sharpOrder (H : Cutoff ρ) (D : ℝ) (n : ℕ) (Z : Trajectory T) (m : ℕ) : Paths H T :=
  pathPower H roughOrder D m true n (centeredPath Z)

theorem sharpOrder_zero (H : Cutoff ρ) (D : ℝ) (n : ℕ) (Z : Trajectory T) :
    sharpOrder H D n Z 0 =
      ContinuousMap.const (Window T) (Chaos.power H roughOrder 0 0 false 0 0) := by
  ext1 t
  apply coeff_injective H roughOrder
  change coeff H _ (Chaos.power H _ _ 0 true _ _) = coeff H _ (Chaos.power H _ _ 0 false _ _)
  rw [Chaos.power_coeff,constant_coeff,Chaos.wickPoly,hermiteT]

theorem sharpOrder_add (H : Cutoff ρ) (R : ProductRule (1/2) roughOrder C)
    (D : ℝ) (n : ℕ) (Z V : Trajectory T) (m : ℕ) :
    sharpOrder H D n (Z + V) m =
      pathTranslate H R m (projectedModes H (1/2) n V) (sharpOrder H D n Z) := by
  ext1 t
  rw [pathTranslate_apply]
  change Chaos.power H _ D m true n (spectrum 0 ((Z+V) t)) =
    translate R H m (Chaos.power H _ 0 1 true n (spectrum 0 (V t)))
      (fun i => Chaos.power H _ D i true n (spectrum 0 (Z t)))
  rw [ContinuousMap.add_apply,add_comm,spectrum_split]
  have he : Chaos.power H (1/2) D 1 true n (spectrum 0 (V t)) =
      Chaos.power H (1/2) 0 1 true n (spectrum 0 (V t)) := by
    apply coeff_injective H _
    rw [Chaos.power_coeff,Chaos.power_coeff,Chaos.wickPoly,Chaos.wickPoly,hermiteT,hermiteT]
  simpa only [Chaos.powerAt_nat,he] using power_shift H R D m (spectrum_real 0 (V t))
    (spectrum_real 0 (Z t)) true n

def shiftTerm (H : Cutoff ρ) (R : ProductRule (1/2) roughOrder C)
    (D : ℝ) (n : ℕ) (Z V : Trajectory T) (m i : ℕ) : Paths H T :=
  m.choose i • factorPath H R (m-i) (projectedModes H (1/2) n V) (sharpOrder H D n Z i)

theorem sharpOrder_polynomial (H : Cutoff ρ) (R : ProductRule (1/2) roughOrder C)
    (D : ℝ) (n : ℕ) (Z V : Trajectory T) (m : ℕ) (u : ℝ) :
    sharpOrder H D n (Z + u • V) m =
      ∑ i ∈ range (m+1), u^(m-i) • shiftTerm H R D n Z V m i := by
  rw [sharpOrder_add H R,projectedModes_smul,pathTranslate]
  apply sum_congr rfl
  intro i _
  rw [shiftTerm,smul_comm]
  congr 1
  ext1 t
  exact factor_smul H R u _ _ _

end Kawasaki.Energy

