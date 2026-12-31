import Kawasaki.EnergyCubeTime
import Kawasaki.WickPaths

/-! The enhanced zero-mean stochastic convolution on an individual continuous path. -/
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
variable {a d : ℝ} {φ₁ : ℕ → ℕ}
variable {W : Fin 3 → Paths H T} {j : Fin 3}

def centeredPath (Z : Trajectory T) : C(Window T,Spectrum) :=
  ⟨fun t => spectrum 0 (Z t),(spectrum_cont 0).comp Z.continuous⟩

def smoothPowers (H : Cutoff ρ) (D : ℝ) (φ : ℕ → ℕ) (Z : Trajectory T)
    (j : Fin 3) (n : ℕ) :=
  Wick.pathPower H roughOrder D (j.val+1) false (φ n) (centeredPath Z)

def WickTriple (D : ℝ) (φ : ℕ → ℕ) (Z : Trajectory T) (W : Fin 3 → Paths H T) :=
  ∀ j, Tendsto (smoothPowers H D φ Z j) atTop (𝓝 (W j))

theorem smoothPowers_data (H : Cutoff ρ) (D : ℝ) (φ : ℕ → ℕ) (Z : Trajectory T)
    (j : Fin 3) (n : ℕ) (s : Window T) :
    data (smoothPowers H D φ Z j n s) = wickApprox ρ D (j.val+1) (φ n) (spectrum 0 (Z s)) := by
  change coeff H _ (Chaos.power H _ D _ false _ (spectrum 0 (Z s))) = _
  rw [Chaos.power_coeff,Chaos.wickPoly,Chaos.smooth_truncation]
  rfl

theorem powers_real (H : Cutoff ρ) (D : ℝ) (φ : ℕ → ℕ) (Z : Trajectory T)
    (j : Fin 3) (n : ℕ) (s : Window T) :
    RealSpectrum (data (smoothPowers H D φ Z j n s)) := by
  rw [smoothPowers_data]
  exact wick_real H (spectrum_real _ _) _ _ _

theorem WickTriple.real (hw : WickTriple D φ Z W) (j : Fin 3) (s : Window T) :
    RealSpectrum (data (W j s)) := by
  exact real_closed.mem_of_tendsto (((data_cont H).tendsto _).comp
    (((continuous_eval_const s).tendsto _).comp (hw j)))
    (Eventually.of_forall fun n => powers_real H D φ Z j n s)

end Kawasaki.Energy

