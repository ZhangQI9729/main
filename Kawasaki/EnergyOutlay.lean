import Kawasaki.EnergyFee

/-! Time integration of continuous energies on the phase path space. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}

def unfoldPath (ht : 0 ≤ T) (X : Trajectory T) (s : ℝ) := X (DPath.point ht s)

theorem unfold_cont (ht : 0 ≤ T) (X : Trajectory T) : Continuous (unfoldPath ht X) :=
  X.continuous.comp (DPath.point_cont ht)

theorem unfold_eq (ht : 0 ≤ T) (X : Trajectory T) (r : Window T) :
    unfoldPath ht X r = X r := by
  rw [unfoldPath,show DPath.point ht r.val = r from Subtype.ext (clipTime_eq r.property)]

theorem integrate_cont (ht : 0 ≤ T) {f : Phase → ℝ} (hf : Continuous f) (s : ℝ) :
    Continuous (fun X : Trajectory T => ∫ t, f (unfoldPath ht X t) ∂timeLaw s) := by
  rw [continuous_iff_continuousAt]
  intro X
  let F : C(Phase,ℝ) := ⟨f,hf⟩
  have hC : Continuous (fun Y : Trajectory T => F.comp Y) := F.continuous_postcomp
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F.comp X‖+1) _ _
    (integrable_const _)
  · exact ae_of_all _ fun t => (hf.comp (continuous_eval_const (DPath.point ht t))).tendsto X
  · exact Eventually.of_forall fun Y => (hf.comp (unfold_cont ht Y)).aestronglyMeasurable
  filter_upwards [(hC.norm.tendsto X).eventually_lt_const
    (show ‖F.comp X‖ < ‖F.comp X‖+1 by linarith)] with Y hy
  exact ae_of_all _ fun t => ((F.comp Y).norm_coe_le_norm (DPath.point ht t)).trans hy.le

def outlay (ht : 0 ≤ T) (ρ : Plane → ℝ) (ν χ : ℝ) (J : ℕ) (X : Trajectory T) :=
  accum (fun s => fee ρ ν χ J (unfoldPath ht X s)) T

theorem outlay_cont (ht : 0 ≤ T) (ρ : Plane → ℝ) (ν χ : ℝ) (J : ℕ) :
    Continuous (outlay ht ρ ν χ J) :=
  integrate_cont ht (fee_cont ρ ν χ J) T

theorem outlay_nested (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hJ : 0 < J) (h : 2*J ≤ n) (X : Trajectory T) :
    outlay ht ρ ν χ J X ≤ multiplier H * outlay ht ρ ν χ n X := by
  have hi (j) := time_int ((fee_cont ρ ν χ j).comp (unfold_cont ht X)) T
  unfold outlay accum
  rw [← integral_const_mul]
  exact integral_mono (hi J) ((hi n).const_mul _) (fun _ => fee_nested H hn hc hJ h _)

def Spends (ht : 0 ≤ T) (ρ : Plane → ℝ) (ν χ : ℝ) (X : Trajectory T) (B : ℝ) :=
  ∀ J : ℕ, 0 < J → outlay ht ρ ν χ J X ≤ B

theorem Spends.mono {ht : 0 ≤ T} (h : Spends ht ρ ν χ X B) (hc : B ≤ C) :
    Spends ht ρ ν χ X C := fun J hJ => (h J hJ).trans hc

end Kawasaki.Energy

