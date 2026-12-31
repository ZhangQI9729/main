import Kawasaki.EnergyShiftGap
import Kawasaki.EnergyPairCost
import Kawasaki.EnergyRectangle

/-! Gronwall estimate keeping the accumulated dissipation on the left. -/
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

theorem Changes.coercive {F f g r : ℝ → ℝ} (h : Changes T F f) (hs : s ∈ Icc 0 T)
    (hK : 0 ≤ K) (hg : Integrable g (timeLaw T)) (hgp : ∀ t, 0 ≤ g t)
    (hr : Integrable r (timeLaw T)) (hrp : ∀ t, 0 ≤ r t) (h₀ : 0 ≤ F 0)
    (hf : ∀ᵐ t ∂timeLaw T, f t + g t ≤ K*F t + r t) :
    F s + accum g s ≤ exp (T*K) * (F 0 + accum r T) := by
  have ht := hs.1.trans hs.2
  have hb : accum (fun _ => K) T ≤ T*K := (time_const ht K).le
  have hu := damped h hs (integrable_const K) (fun _ => hK) hb (integrable_const 0)
    (fun _ => le_rfl) hg hgp hr hrp h₀ (by simpa using hf)
  simpa [tilt,accum] using hu

def dissipation (ht : 0 ≤ T) (ρ : Plane → ℝ) (ν χ : ℝ) (m n : ℕ) (X : Trajectory T)
    (t : ℝ) := ν/4*gradAt ρ m (unfoldPath ht X t) + χ/4*fourthAt ρ n (unfoldPath ht X t)

theorem dis_int (ht : 0 ≤ T) (ρ : Plane → ℝ) (ν χ : ℝ) (m n : ℕ) (X : Trajectory T) :
    Integrable (dissipation ht ρ ν χ m n X) (timeLaw T) :=
  ((time_int ((gradAt_cont ρ m).comp (unfold_cont ht X)) T).const_mul _).add
    ((time_int ((fourthAt_cont ρ n).comp (unfold_cont ht X)) T).const_mul _)

theorem dis_nn (ht : 0 ≤ T) (ρ : Plane → ℝ) (hn : 0 ≤ ν) (hc : 0 ≤ χ) (m n : ℕ)
    (X : Trajectory T) (t : ℝ) : 0 ≤ dissipation ht ρ ν χ m n X t :=
  add_nonneg (mul_nonneg (by positivity) (grad_nn _ _)) (mul_nonneg (by positivity) (sq_nonneg _))

end Kawasaki.Energy

