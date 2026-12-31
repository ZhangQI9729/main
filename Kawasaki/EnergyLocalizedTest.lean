import Kawasaki.EnergyDiskIncrement

/-! Smooth bounded tests and their localization on a finite time window. -/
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

structure SmoothTest (f : Phase → ℝ) (B : ℝ) : Prop where
  diff : Differentiable ℝ f
  bound : ∀ x, |f x| ≤ B
  lip : ∃ c : ℝ, 0 ≤ c ∧ ∀ x y, |f x - f y| ≤ c * ‖x-y‖

theorem SmoothTest.nn (g : SmoothTest f B) : 0 ≤ B := (abs_nonneg _).trans (g.bound 0)

def localizedTest (ht : 0 ≤ T) (H : Cutoff ρ) (D M ν A χ r₀ : ℝ) (n : ℕ) (z : Phase)
    (l : Window T) (f : Phase → ℝ) (p : Phase) (w : Noise T) :=
  zeta ht H D ν r₀ n z w * f (diskRun ht ρ D M ν A χ n p w l)

theorem SmoothTest.meas (g : SmoothTest f B) (ht : 0 ≤ T) (H : Cutoff ρ)
    (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ) (D M A : ℝ) (l : Window T) (p : Phase) :
    Measurable (fun w => f (diskRun ht ρ D M ν A χ n p w l)) :=
  g.diff.continuous.measurable.comp ((continuous_eval_const l).measurable.comp
    (diskRun_fixed_meas ht H hn hν hc D M A p))

theorem SmoothTest.localized_meas (g : SmoothTest f B) (ht : 0 ≤ T) (H : Cutoff ρ)
    (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ) (D M A r₀ : ℝ) (z : Phase) (l : Window T) (p : Phase) :
    Measurable (localizedTest ht H D M ν A χ r₀ n z l f p) :=
  (zeta_cont ht H D ν r₀ n z).measurable.mul (g.meas ht H hn hν hc D M A l p)

theorem SmoothTest.localized_bound (g : SmoothTest f B) (ht : 0 ≤ T) (H : Cutoff ρ)
    (D M ν A χ r₀ : ℝ) (n : ℕ) (z : Phase) (l : Window T) (p : Phase) (w : Noise T) :
    |localizedTest ht H D M ν A χ r₀ n z l f p w| ≤ B := by
  rw [localizedTest,abs_mul]
  exact (mul_le_mul_of_nonneg_right (zeta_bound _ _ _ _ _ _ _ _) (abs_nonneg _)).trans
    (by rw [one_mul]; exact g.bound _)

theorem SmoothTest.localized_int [IsProbabilityMeasure Q] (g : SmoothTest f B)
    (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ) (D M A r₀ : ℝ)
    (z : Phase) (l : Window T) (p : Phase) :
    Integrable (localizedTest ht H D M ν A χ r₀ n z l f p) Q :=
  Integrable.of_bound (g.localized_meas ht H hn hν hc D M A r₀ z l p).aestronglyMeasurable B
    (ae_of_all _ (g.localized_bound ht H D M ν A χ r₀ n z l p))

end Kawasaki.Energy

