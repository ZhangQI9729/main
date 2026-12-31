import Kawasaki.EnergyProductIntegral

/-! L¹ bound for a difference of renormalized cubic Fourier coordinates. -/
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
variable {F G V W : ℝ → ℝ} {Z₀ : ℝ → Rough H} {ε δ : ℝ}

def cubicPath (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M : ℝ) (J : ℕ) (i : RealMode)
    (X : Trajectory T) (t : ℝ) := cubicAt ρ D M J i (unfoldPath ht X t)

theorem cubicPath_cont (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M : ℝ) (J : ℕ) (i : RealMode)
    (X : Trajectory T) : Continuous (cubicPath ht ρ D M J i X) :=
  (cubicAt_cont ρ D M J i).comp (unfold_cont ht X)

theorem TestBound.integrated (h : TestBound ρ C) (hz : Continuous Z₀)
    (hm : FixedMass Z₀ T M) (he : ∀ s, unfoldPath ht Z s = loc (Z₀ s))
    (hk : ∀ s ∈ Icc 0 T, fieldSize (Z₀ s) ≤ K)
    (hl : ∫ t, powerSize χ D J (Z₀ t)^8 ∂timeLaw T ≤ L)
    (hx : Spends ht ρ ν χ (X-Z) B) (hy : Spends ht ρ ν χ (Y-Z) B)
    (hd : Spends ht ρ ν χ (X-Y) δ)
    (hn : 0 < ν) (hc : 0 < χ) (hJ : 0 < J) (hi : i ∈ cut (2*J)) :
    ∫ t, |cubicPath ht ρ D M J i X t - cubicPath ht ρ D M J i Y t| ∂timeLaw T ≤
      testFactor C i * (√(2*(δ/ν)) * √(panelLimit T K L ν χ B)) := by
  have hu : ∫ t, 2*gradAt ρ J (unfoldPath ht (X-Y) t) ∂timeLaw T ≤ 2*(δ/ν) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hd.grad_bound hn hc.le hJ) (by norm_num)
  refine sqrt_cauchy (continuous_const.mul ((gradAt_cont ρ J).comp (unfold_cont ht (X-Y))))
    (panel_cont ht K D χ J hz (X-Z) (Y-Z)) ((cubicPath_cont ht ρ D M J i X).sub
      (cubicPath_cont ht ρ D M J i Y)) (fun _ => mul_nonneg (by norm_num) (grad_nn _ _))
      (fun _ => panel_nn _ _ _ _ _ _ _) ?_ (testFactor_nn h i) hu
      (panel_int K hz hx hy hn hc hJ hl)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' := Ioc_subset_Icc_self hs
  have hp := h.point (show RealAt M (Z₀ s) from hm s hs') hc hJ hi (hk s hs') D
    (unfoldPath ht X s) (unfoldPath ht Y s)
  rw [← he] at hp
  exact hp

end Kawasaki.Energy

