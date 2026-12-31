import Kawasaki.EnergyMixedGrid

/-! Bounds on the mixed product against a fixed real Fourier mode. -/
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

theorem mixedGrid_limit (hz : RealSpectrum (data z)) (M L : ℝ)
    (m : ℕ) (i : RealMode) (p q : Phase) :
    Tendsto (fun J => mixedGrid ρ M L m J i p q z) atTop
      (𝓝 (mixedAt ρ M L m i p q (data z))) := by
  have hl : Tendsto (fun J : ℕ => approx J z) atTop (𝓝 z) :=
    (smooth_tendsto H roughOrder z).comp tendsto_natCast_atTop_atTop
  have h := mixedAt_cont (continuous_const (y := p)) (continuous_const (y := q))
    (data_cont H) ρ M L m i
  apply ((h.tendsto z).comp hl).congr'
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop m,Reversal.eventual_cut i] with
    J hj hm hi
  exact (mixedGrid_eq hm hj (cut_subset (by omega) hi) hz _ _ _ _).symm

def mixedCost (H : Cutoff ρ) (C : ℝ) (i : RealMode) :=
  C * quadCost * H.smoothC * √(1+rate i)

theorem TestBound.mixed_nonneg (h : TestBound ρ C) (H : Cutoff ρ) (i : RealMode) :
    0 ≤ mixedCost H C i := by
  have := h.pos
  have := H.smoothC_pos
  have := quad_pos
  unfold mixedCost
  positivity

theorem TestBound.mixed_grid (h : TestBound ρ C) (hJ : 0 < J) (hi : i ∈ cut (2*J))
    (hz : RealSpectrum (data z)) (f g : Grid (quadN J) → ℝ) :
    |dot (testWave J i * f * g) (valGrid J (quadN J) z)| ≤
    mixedCost H C i * ‖z‖ * one f * one g := by
  apply (h.threeH _ (by unfold quadN; omega) _ _ _ _).trans
  rw [testWave_one hi]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (one_nonneg f)) (one_nonneg g)
  have hn := size_val hJ (by unfold quadN; omega : 2*J ≤ quadN J) hz
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn h.pos.le)
    (sqrt_nonneg _)).trans (le_of_eq (by unfold fieldSize mixedCost; ring))

end Kawasaki.Energy

