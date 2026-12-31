import Kawasaki.NoiseWindow
import Kawasaki.WindowTail

/-! Dyadic telescoping for a scalar Fourier block of a Gaussian Wick
power. Radius one is zero, all radii above the box give the full power. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}
variable {B D r : ℝ}
variable {ρ : Plane → ℝ} {ψ φ : Frequency → ℝ} {J L n l : ℕ} {q : ℕ} {v₀ : Torus} {z₀ : ℂ}

def scalarCost (B : ℝ) (q p : ℕ) := pointCost 0 q p (ceilingCost B) B

def scalarTail (B : ℝ) (q p l : ℕ) := windowTail (scalarCost B q p) (2*p) l

theorem scalarTail_nonneg (hB : 0 < B) (q : ℕ) (hp : 0 < p) (l : ℕ) :
    0 ≤ scalarTail B q p l :=
  windowTail_nonneg (pointCost_nonneg _ _ _ _ hB.le) (by omega) l

theorem scalarTail_limit (B : ℝ) (q : ℕ) (hp : 0 < p) :
    Tendsto (scalarTail B q p) atTop (𝓝 0) := windowTail_limit _ (by omega)

variable (a : Critical K β Q δ m c B D r C) (H : Cutoff ρ) (hp : 0 < p)
    (hq : q ≤ 3) (hz : ‖z₀‖ ≤ 1)
include a H hp hq hz

theorem Critical.row_window (j : ℕ) (v₀ : Torus) :
    WindowEstimate (gaussianMeasure K Q)
      (rowStage K Q ρ p q j (Chaos.row N ρ j z₀ v₀)) (2*p) (scalarCost B q p) := by
  refine ⟨?_,by omega,pointCost_nonneg _ _ _ _ a.hB.le,?_⟩
  · intro b J
    let g := Chaos.row N ρ j z₀ v₀
    have hl : AllLp (gaussianMeasure K Q) (fun z => evaluate g (sample K Q q (stage ρ J) z)) :=
      AllLp.finset _ fun _ _ => (AllLp.const _).mul (sampled_lp a.cov.nonnegative _ _ _ _)
    simpa only [rowStage,div_eq_mul_inv] using hl.mul (AllLp.const (factorRow p j)⁻¹)
  · intro n b i hi hi'
    have hd := stage_compatible a.cov H hi hi' le_rfl
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n))
    have he := (hd.point a.cov.nonnegative 0 hp (by omega : q ≤ 4) H j v₀ z₀ hz).2
    have hw := Kawasaki.weight_pos 2 j
    change (∫ z, ‖rowStage K Q ρ p q j (Chaos.row N ρ j z₀ v₀) false i z -
      rowStage K Q ρ p q j (Chaos.row N ρ j z₀ v₀) false (2^n) z‖^(2*p)
      ∂gaussianMeasure K Q) ≤ _
    simp_rw [rowStage_pow K Q ρ hp]
    rw [integral_div,div_le_iff₀ hw]
    exact he.trans (mul_le_mul_of_nonneg_right (window_cost a.hB 0 q p n) hw.le)

theorem Critical.stage_difference (hi : 2^l ≤ J) (hl : 2^l ≤ L) (j : ℕ) (v₀ : Torus) :
    (∫ z, evaluate (Chaos.row N ρ j z₀ v₀)
      (sample K Q q (stage ρ J) z - sample K Q q (stage ρ L) z) ^ (2*p)
      ∂gaussianMeasure K Q) ≤ scalarTail B q p l * dyadicWeight 2 j := by
  have he := (a.row_window H hp hq hz j v₀).uniform hi hl
  simp_rw [rowStage_pow K Q ρ hp] at he
  rw [integral_div] at he
  exact (div_le_iff₀ (Kawasaki.weight_pos _ _)).mp he

theorem Critical.sample_block (hq' : 0 < q) (j : ℕ) (v₀ : Torus) :
    (∫ z, evaluate (Chaos.row N ρ j z₀ v₀) (sample K Q q 1 z) ^ (2*p)
      ∂gaussianMeasure K Q) ≤ scalarTail B q p 0 * dyadicWeight 2 j := by
  have he := a.stage_difference H hp hq hz (by simp : 2^0 ≤ 2*N+2) (by simp : 2^0 ≤ 1) j v₀
  simp_rw [stage_end K Q H q (by omega : 1 < 2*N+2) (by omega),stage_start K Q ρ hq',
    sub_zero] at he
  exact he

theorem Critical.error_block (hJ : 1 < J) (hl : 2^l ≤ J) (j : ℕ) (v₀ : Torus) :
    (∫ z, evaluate (Chaos.row N ρ j z₀ v₀) (noiseError K Q C ρ q J (gaussianGrid N 1 z)) ^ (2*p)
      ∂gaussianMeasure K Q) ≤ scalarTail B q p l * dyadicWeight 2 j := by
  have he := a.stage_difference H hp hq hz (by omega : 2^l ≤ 2*N+J) hl j v₀
  simp_rw [stage_end K Q H q (by omega : 1 < 2*N+J) (by omega),
    show stage ρ J = cutSymbol ρ J by funext; simp [stage,hJ.not_ge]] at he
  simp_rw [noiseError,a.sample_one,sample_cut K Q q H (by omega : 0 < J)]
  exact he

end Kawasaki.Auxiliary
