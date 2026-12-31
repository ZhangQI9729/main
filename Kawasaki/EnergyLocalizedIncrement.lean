import Kawasaki.EnergyLocalizedTest

/-! Difference-quotient bounds for the localized tests. -/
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

theorem SmoothTest.initial_increment (g : SmoothTest f B)
    (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ)
    (D M A r₀ : ℝ) (z : Phase) (l : Window T) (p q : Phase) :
    ∃ L : ℝ, ∀ w, zeroStart ht w → ∀ t : ℝ,
      |localizedTest ht H D M ν A χ r₀ n z l f (p+t • q) w -
        localizedTest ht H D M ν A χ r₀ n z l f p w| ≤ |t| * L := by
  obtain ⟨c,hc₀,hl⟩ := g.lip
  refine ⟨c * (√(fixedFactor ρ D ν A χ T n) * ‖q‖),fun w hw t => ?_⟩
  rw [localizedTest,localizedTest,← mul_sub,abs_mul,mul_left_comm |t|]
  refine (mul_le_mul_of_nonneg_right (zeta_bound _ _ _ _ _ _ _ _) (abs_nonneg _)).trans ?_
  rw [one_mul]
  exact (hl _ _).trans (mul_le_mul_of_nonneg_left
    (diskRun_initial_increment H hn hν hc D M A p q hw l t) hc₀)

theorem SmoothTest.noise_increment (g : SmoothTest f B)
    (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ)
    (D M A : ℝ) (hr : 0 < r₀) (z : Phase) (l : Window T) (p : Phase)
    (hb : PredictableControl Q K β) (hK : 0 ≤ K) :
    ∃ L : ℝ, ∀ w, zeroStart ht w → ∀ t : ℝ, |t| ≤ 1 →
      |localizedTest ht H D M ν A χ r₀ n z l f p (w+t • integratedSignal ht (β w)) -
        localizedTest ht H D M ν A χ r₀ n z l f p w| ≤ |t| * L := by
  obtain ⟨c,hc₀,hl⟩ := g.lip
  obtain ⟨L,hL⟩ := zeta_lipschitz ht H D ν hr n z hb hK
  refine ⟨c * (√(fixedFactor ρ D ν A χ T n * T) * K) + L*B,fun w hw t hu => ?_⟩
  let v := w+t • integratedSignal ht (β w)
  let Z := zeta ht H D ν r₀ n z
  let Y (x) := f (diskRun ht ρ D M ν A χ n p x l)
  change |Z v * Y v - Z w * Y w| ≤ _
  rw [show Z v * Y v - Z w * Y w = Z v * (Y v-Y w) + (Z v-Z w)*Y w by ring,mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,mul_left_comm |t|]
    refine (mul_le_mul_of_nonneg_right (zeta_bound _ _ _ _ _ _ _ _) (abs_nonneg _)).trans ?_
    rw [one_mul]
    exact (hl _ _).trans (mul_le_mul_of_nonneg_left
      (diskRun_noise_increment H hn hν hc D M A p hw (hb.lp w) hK (hb.bound w) l t) hc₀)
  rw [abs_mul,← mul_assoc]
  exact mul_le_mul (hL w t hu) (g.bound _) (abs_nonneg _) ((abs_nonneg _).trans (hL w t hu))

end Kawasaki.Energy

