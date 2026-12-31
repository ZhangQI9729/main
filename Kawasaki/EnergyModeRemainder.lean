import Kawasaki.EnergyLightBalance

/-! Time-integrated error in the cube tested against a fixed mode. -/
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

def oneGap (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M χ : ℝ) (φ : ℕ → ℕ)
    (m n : ℕ) (X Z : Trajectory T) (i : RealMode) (t : ℝ) :=
  |component ρ m (unfoldPath ht Z t) i *
      (cubicPath ht ρ D M n i X t-renormalized ht ρ D M χ φ i X t)|

def weightMode (ρ : Plane → ℝ) (m : ℕ) (Z : Trajectory T) (i : RealMode) :
    C(Window T, ℝ) :=
  ⟨fun s => component ρ m (Z s) i,by
    simp only [component,row,spectrum_read,amplitudes]
    exact continuous_const.mul (continuous_const.mul ((phase_eval i).comp Z.continuous))⟩

theorem oneGap_int (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M χ : ℝ) (φ : ℕ → ℕ)
    (m n : ℕ) (X Z : Trajectory T) (i : RealMode) :
    Integrable (oneGap ht ρ D M χ φ m n X Z i) (timeLaw T) := by
  have hi := (time_int (cubicPath_cont ht ρ D M n i X) T).sub
    (l1_int (renormalized ht ρ D M χ φ i X))
  exact (hi.bdd_mul ((weightMode ρ m Z i).continuous.comp (DPath.point_cont ht)).aestronglyMeasurable
    (ae_of_all _ fun t => (weightMode ρ m Z i).norm_coe_le_norm (DPath.point ht t))).abs

theorem Solves.oneGap_limit (hx : Solves ht ρ M D ν A χ φ p w X)
    (hc : 0 < χ) (m : ℕ) (Z : Trajectory T) (i : RealMode) :
    Tendsto (fun n => accum (oneGap ht ρ D M χ φ m (φ n) X Z i) T) atTop (𝓝 0) := by
  let U := renormalized ht ρ D M χ φ i X
  let F := weightMode ρ m Z i
  have hl := ((hx.cubic hc i).dist (tendsto_const_nhds (x := U))).const_mul ‖F‖
  rw [show renormalized ht ρ D M χ φ i X = U from rfl,dist_self,mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun n => accum_nonneg (fun _ => abs_nonneg _) _) fun n => ?_
  have hi := time_int (cubicPath_cont ht ρ D M (φ n) i X) T
  have he : dist (packedCube ht ρ D M (φ n) i X) U =
      ∫ t, |cubicPath ht ρ D M (φ n) i X t-U t| ∂timeLaw T := by
    rw [l1_distance]; apply integral_congr_ae
    filter_upwards [hi.coeFn_toL1] with t hh
    rw [packedCube,hh]
  rw [he,← integral_const_mul]
  apply integral_mono (oneGap_int _ _ _ _ _ _ _ _ _ _ _) (((hi.sub (l1_int U)).abs).const_mul _)
  intro t
  rw [oneGap,abs_mul]
  exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm (DPath.point ht t)) (abs_nonneg _)

end Kawasaki.Energy

