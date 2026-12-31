import Kawasaki.EnergyLocalizedIncrement

/-! Differentiate a test of a trajectory by evaluation at the requested time. -/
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
variable {z : Phase} {v : Noise T} {l : Window T}
variable {b : ℝ → Phase}
variable {Q : Measure (Noise T)} {σ : ℝ}
variable {W : Fin 3 → Paths H T} {h : Window T} {J : Noise T → Trajectory T}

variable {β : Noise T → ℝ → Phase} {ξ : Noise T → ℝ} {hr : 0 < r₀}
variable {f : Phase → ℝ} {c : ℝ}

theorem SmoothTest.path (g : SmoothTest f B) {Y : ℝ → Trajectory T}
    (hy : HasDerivAt Y V 0) (l : Window T) :
    HasDerivAt (fun u => f (Y u l)) (fderiv ℝ f (Y 0 l) (V l)) 0 :=
  by
    have he := (ContinuousMap.evalCLM ℝ l).hasFDerivAt.comp_hasDerivAt 0 hy
    exact (g.diff _).hasFDerivAt.comp_hasDerivAt 0 he

def initialSlope (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (D M ν A χ r₀ : ℝ) (z : Phase)
    (l : Window T) (f : Phase → ℝ) (p q : Phase) (w : Noise T) :=
  zeta ht H D ν r₀ n z w * fderiv ℝ f (diskRun ht ρ D M ν A χ n p w l)
    (initialDerivative ht H hn D M ν A χ p q w l)

theorem SmoothTest.initial_slope (g : SmoothTest f B)
    (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ)
    (D M A r₀ : ℝ) (z : Phase) (l : Window T) (p q : Phase) (hw : zeroStart ht w) :
    HasDerivAt (fun t : ℝ => localizedTest ht H D M ν A χ r₀ n z l f (p+t • q) w)
      (initialSlope ht H hn D M ν A χ r₀ z l f p q w) 0 := by
  have e := g.path (diskRun_initial ht H hn hν hc D M A p q hw) l
  simp only [zero_smul,add_zero] at e
  exact e.const_mul (zeta ht H D ν r₀ n z w)

theorem SmoothTest.noise_slope (g : SmoothTest f B)
    (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ)
    (D M A : ℝ) (hr : 0 < r₀) (z : Phase) (l : Window T) (p q : Phase)
    (hw : zeroStart ht w) (hb : MemLp (stoppedControl ht H hn D M ν A χ r₀ z p q w) 2 (timeLaw T))
    (hu : HasDerivAt (fun t : ℝ => zeta ht H D ν r₀ n z
      (w+t • integratedSignal ht (stoppedControl ht H hn D M ν A χ r₀ z p q w))) a 0) :
    HasDerivAt (fun t : ℝ => localizedTest ht H D M ν A χ r₀ n z l f p
      (w+t • integratedSignal ht (stoppedControl ht H hn D M ν A χ r₀ z p q w)))
      (a * f (diskRun ht ρ D M ν A χ n p w l) +
        l.val * initialSlope ht H hn D M ν A χ r₀ z l f p q w) 0 := by
  by_cases h : ‖enhancedHeat ht H D ν n z w‖ ≤ 2*r₀
  · have hb' : integratedSignal ht (stoppedControl ht H hn D M ν A χ r₀ z p q w) =
        controlPath ht (initialDerivative ht H hn D M ν A χ p q w) := by
      rw [stoppedControl,stoppedSignal_active hw hr h,integratedSignal_path]
    rw [hb'] at hu ⊢
    have he := hu.mul (g.path (diskRun_control ht H hn hν hc D M A p q hw) l)
    simp only [zero_smul,add_zero,timeRamp,ContinuousMap.coe_mk,map_smul,smul_eq_mul] at he
    unfold localizedTest initialSlope
    rw [mul_left_comm l.val]
    exact he
  have he := hu.mul (g.path (diskRun_driving ht H hn hν hc D M A p hw
    ((integratedSignal_adds ht hb w).start ht)) l)
  have hz : zeta ht H D ν r₀ n z w = 0 := localizer_zero hr (not_le.mp h).le
  unfold initialSlope
  simp only [zero_smul,add_zero,hz,zero_mul,mul_zero] at he ⊢
  exact he

end Kawasaki.Energy

