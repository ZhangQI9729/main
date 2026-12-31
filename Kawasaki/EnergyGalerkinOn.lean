import Kawasaki.EnergyGalerkinLimit
import Kawasaki.EnergyEnhancedStarts

/-! Strong spectral approximation and identification with the unique shifted solution on one interval. -/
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

structure GalerkinOn (ht : 0 ≤ T) (H : Cutoff ρ) (M D ν A χ : ℝ) (w : Noise T)
    (W : Fin 3 → Paths H T) (F : Phase → Trajectory T) (φ : ℕ → ℕ) : Prop where
  linear : LinearReference ht H M ν w (viewPath (W 0))
  sharp : Tendsto (fun j => sharpPowers H D (φ j) (viewPath (W 0))) atTop (𝓝 W)
  finite : ∀ n, 0 < n → ∀ p, Galerkin ht ρ D M ν A χ n p w (diskRun ht ρ D M ν A χ n p w)
  limit : ∀ p, Tendsto (fun j => diskRun ht ρ D M ν A χ (φ j) p w) atTop (𝓝 (F p))
  equation : ∀ p R, EnhancedEquation ht M ν A χ p (viewPath (W 0)) W R ↔
    R = F p - viewPath (W 0)

theorem GalerkinOn.refine {F : Phase → Trajectory T}
    (h : GalerkinOn ht H M D ν A χ w W F φ) (hψ : Tendsto ψ atTop atTop)
    {δ : ℕ → ℕ} (he : φ ∘ ψ =ᶠ[atTop] δ) :
    GalerkinOn ht H M D ν A χ w W F δ := by
  refine ⟨h.linear,(h.sharp.comp hψ).congr' ?_,h.finite,fun p =>
    ((h.limit p).comp hψ).congr' ?_,h.equation⟩
  · filter_upwards [he] with j hj
    exact congrArg (fun n => sharpPowers H D n (viewPath (W 0))) hj
  · filter_upwards [he] with j hj
    exact congrArg (fun n => diskRun ht ρ D M ν A χ n p w) hj

end Kawasaki.Energy

