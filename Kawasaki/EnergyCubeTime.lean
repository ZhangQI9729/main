import Kawasaki.EnergyCubeGrowth

/-! Projection convergence in time L¹ to the genuine function-space cubic. -/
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

def ordinaryPath (ht : 0 ≤ T) (ρ : Plane → ℝ) (M : ℝ) (i : RealMode)
    (X : Trajectory T) (s : ℝ) :=
  cubeOn i (constant4 M + function4 ρ (unfoldPath ht X s))

def ordinarySequence (ht : 0 ≤ T) (ρ : Plane → ℝ) (M : ℝ) (i : RealMode)
    (X : Trajectory T) (φ : ℕ → ℕ) (n : ℕ) (s : ℝ) :=
  cubeMode ρ M (φ n) i (unfoldPath ht X s)

theorem FiniteEnergy.ordinary (hx : FiniteEnergy ht ρ χ X) (H : Cutoff ρ) (hc : 0 < χ)
    (hφ : Tendsto φ atTop atTop) (M : ℝ) (i : RealMode) :
    TimeLimit T (ordinarySequence ht ρ M i X φ) (ordinaryPath ht ρ M i X) := by
  have hf : MemLp (fun t => function4 ρ (unfoldPath ht X t)) (↑(4:ℕ)) (timeLaw T) := by
    simpa using hx.2.2 hc
  have hb := (((integrable_const (μ := timeLaw T) (1:ℝ)).add
    (((integrable_const (μ := timeLaw T) (‖constant4 M‖^4)).add
      ((hf.integrable_norm_pow (by decide)).const_mul (H.smoothC^4))).const_mul 8)).const_mul
        (cubeWeight i))
  refine TimeLimit.of_bound (fun n => time_int ((cubeMode_cont ρ M (φ n) i).comp
    (unfold_cont ht X)) T) hb ?_ ?_
  · filter_upwards [hφ.eventually (eventually_gt_atTop 0)] with n hn
    exact hx.1.mono fun _ hp => hp.ordinary_bound H hn M i
  filter_upwards [hx.1] with s hs
  have hh := ((cubeOn_cont i).tendsto _).comp
    (((hs.converges H).comp hφ).const_add (constant4 M))
  exact hh.congr' ((hφ.eventually (eventually_gt_atTop 0)).mono fun _ hj =>
    (cubeMode_eq H hj M i _).symm)

end Kawasaki.Energy

