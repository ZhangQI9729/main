import Kawasaki.EnergyTwinError

/-! An integrable upper bound on the difference growth rate, independent of the cutoff. -/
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

def differenceFactor (C ν A χ U : ℝ) :=
  1 + 4/ν*A^2 + 3*ν/16*(threshold C ν χ)^16*(4+U^16+U^8)

theorem differenceFactor_pos (hn : 0 < ν) (C A χ U : ℝ) : 0 < differenceFactor C ν A χ U := by
  unfold differenceFactor
  positivity

theorem noiseRate_bound (hn : 0 < ν) (C A χ U : ℝ) (hb : 0 ≤ B) :
    noiseRate C ν A χ U (4*B) ≤ differenceFactor C ν A χ U * (1+B) := by
  set a := 4/ν*A^2
  set b := 3*ν/16*(threshold C ν χ)^16
  have ha : 0 ≤ a := by unfold a; positivity
  have hu : 0 ≤ b := by unfold b; positivity
  have he : noiseRate C ν A χ U (4*B) = a + b*(1+U^16+U^8+4*B) := by
    unfold noiseRate penalty a b
    ring
  rw [he]
  change _ ≤ (1+a+b*(4+U^16+U^8))*(1+B)
  linarith only [ha,hu,hb,mul_nonneg ha hb,show 0 ≤ b*(U^16+U^8)*B by positivity]

def twinGrowth (ht : 0 ≤ T) (K : ℝ) (X Y : Trajectory T) (t : ℝ) :=
  K*(1+(gradFull (unfoldPath ht X t)+gradFull (unfoldPath ht Y t)))*
    ‖unfoldPath ht (X-Y) t‖^2

theorem FiniteEnergy.growth_int (hx : FiniteEnergy ht ρ χ X)
    (hy : FiniteEnergy ht ρ χ Y) (K : ℝ) :
    Integrable (twinGrowth ht K X Y) (timeLaw T) := by
  have he := ((integrable_const (1:ℝ)).add (hx.2.1.add hy.2.1)).const_mul K
  refine he.mul_bdd (c := ‖massPath (X-Y)‖) ((unfold_cont ht (X-Y)).norm.pow 2).aestronglyMeasurable ?_
  exact ae_of_all _ fun s => (massPath (X-Y)).norm_coe_le_norm (DPath.point ht s)

end Kawasaki.Energy

