import Kawasaki.EnergyMildIdentification
import Kawasaki.EnergyDiskObservation
import Kawasaki.EnergyEnhancedEquation

/-! A path satisfying the martingale observations solves the enhanced equation with the same noise. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}

variable {ht : 0 ≤ T} {w : Noise T} {X Y Z : Trajectory T} {p : Phase} {q : Frequency}
  {b : ℝ} {U F L : ℝ → ℝ}
variable {W : Fin 3 → Paths H T} {δ : ℝ} {ψ : ℕ → ℕ}
open Wick
variable {κ : ℝ} {R : Fin 3 → C(Window T,Little H (-κ))} {ξ : C(Window T,Spectrum)}
open Convolution

theorem Tracks.solves (h : Tracks ht M D ν A χ φ p w X x f) (hφ : StrictMono φ) (hc : 0 < χ) :
    Solves ht ρ M D ν A χ φ p w X := by
  have he (i : RealMode) : renormalized ht ρ D M χ φ i X = ((h.ready.mode_int i).toL1 _) := by
    rw [renormalized,if_neg hc.ne']
    exact (h.ready.cube_limit hφ hc i h.values).limUnder_eq
  refine ⟨h.init,fun _ i => ?_,fun i s => ?_⟩
  · rw [he]
    exact h.ready.cube_limit hφ hc i h.values
  rw [he,weakNoise_obs ht h.ready h.values ν A i s]
  exact h.equation i s

theorem Tracks.enhanced (h : Tracks ht M D ν A χ φ p w X x f)
    (hn : 0 < ν) (hc : 0 < χ) (hφ : StrictMono φ)
    (hz : LinearReference ht H M ν w Z) (hw : WickTriple D φ Z W) :
    EnhancedEquation ht M ν A χ p Z W (X-Z) := by
  have hr : Reference ht H M D ν A χ φ w X := ⟨x,f,h.ready,h.values,h.equation⟩
  apply (hw.enhanced_iff hφ.tendsto_atTop hc hz).mpr
  rw [sub_add_cancel]
  exact ⟨h.solves hφ hc,hr.linear_diff hz hn hc.le⟩

end Kawasaki.Energy

