import Kawasaki.EnergyBandCubic

/-! The ordinary differential equation on the Fourier disk. -/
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

def bandVector (ρ : Plane → ℝ) (D M ν A χ : ℝ) (n : ℕ) (v : Modes n × Modes n) : Modes n :=
  fun i => (linearPart ν A i.val (synthesize n v.1) +
    A*rate i.val*amplitudes (synthesize n v.2) i.val -
    χ*rate i.val*sharpCube ρ D M n i.val (synthesize n (v.1 + v.2))) / √(rate i.val)

theorem bandVector_smooth (H : Cutoff ρ) (hn : 0 < n) (D M ν A χ : ℝ) :
    ContDiff ℝ 1 (bandVector ρ D M ν A χ n) := by
  apply contDiff_pi.mpr
  intro i
  have hx := (synthesize_coord n i.val).comp
    (contDiff_fst (𝕜 := ℝ) (n := 1) (E := Modes n) (F := Modes n))
  have hy := (synthesize_coord n i.val).comp
    (contDiff_snd (𝕜 := ℝ) (n := 1) (E := Modes n) (F := Modes n))
  have hc := (sharpCube_smooth H hn D M i.property).comp
    (contDiff_fst.add (contDiff_snd (𝕜 := ℝ) (n := 1) (E := Modes n) (F := Modes n)))
  unfold bandVector linearPart amplitudes
  exact (((contDiff_const.mul (contDiff_const.mul hx)).add
    (contDiff_const.mul (contDiff_const.mul hx))).add
    (contDiff_const.mul (contDiff_const.mul hy)) |>.sub
    (contDiff_const.mul hc)).div_const _

def coordinates (ht : 0 ≤ T) (n : ℕ) (Z : Trajectory T) (t : ℝ) : Modes n :=
  analyze n (unfoldPath ht Z t)

theorem coordinates_cont (ht : 0 ≤ T) (n : ℕ) (Z : Trajectory T) : Continuous (coordinates ht n Z) :=
  (analyze_cont n).comp (unfold_cont ht Z)

theorem bandVector_eval (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M ν A χ : ℝ)
    (X Z : Trajectory T) (hn : ∀ u, InBand n (X u)) (t : ℝ) (hi : i ∈ cut n) :
    √(rate i) * bandVector ρ D M ν A χ n (coordinates ht n X t,coordinates ht n Z t) ⟨i,hi⟩ =
      galSpeed ht ρ D M ν A χ n X (diskPath n Z) i t := by
  have hh : InBand n (unfoldPath ht X t) := hn _
  simp only [bandVector,coordinates,synthesize_add,synthesize_analyze,hh.disk_eq]
  rw [mul_div_cancel₀ _ (sqrt_pos.mpr (rate_pos i)).ne']
  rfl

end Kawasaki.Energy

