import Kawasaki.EnergyCombinedWork

/-! Cancel the common driving noise before differentiating any mode. -/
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

theorem sub_amp (p q : Phase) (i : RealMode) :
    amplitudes (p-q) i = amplitudes p i-amplitudes q i := by
  simp only [amplitudes,lp.coeFn_sub,Pi.sub_apply,mul_sub]

theorem sub_linear (ν A : ℝ) (p q : Phase) (i : RealMode) :
    linearPart ν A i (p-q) = linearPart ν A i p - linearPart ν A i q := by
  simp only [linearPart,sub_amp]; ring

theorem unfold_at (ht : 0 ≤ T) (X : Trajectory T) (hs : s ∈ Icc 0 T) :
    unfoldPath ht X s = X ⟨s,hs⟩ :=
  unfold_eq ht X ⟨s,hs⟩

def cubeDiff (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M χ : ℝ) (φ : ℕ → ℕ) (i : RealMode)
    (X Y : Trajectory T) (t : ℝ) :=
  renormalized ht ρ D M χ φ i X t - renormalized ht ρ D M χ φ i Y t

def modeRate (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M ν A χ : ℝ) (φ : ℕ → ℕ)
    (X Y : Trajectory T) (i : RealMode) (t : ℝ) :=
  linearPart ν A i (unfoldPath ht (X-Y) t) - χ*rate i*cubeDiff ht ρ D M χ φ i X Y t

theorem Solves.mode_rate (hx : Solves ht ρ M D ν A χ φ p w X)
    (hy : Solves ht ρ M D ν A χ φ q w Y) (i : RealMode) :
    Changes T (fun t => amplitudes (unfoldPath ht (X-Y) t) i)
      (modeRate ht ρ D M ν A χ φ X Y i) := by
  have hi (Z : Trajectory T) : Integrable
      (fun t => linearPart ν A i (unfoldPath ht Z t)) (timeLaw T) :=
    time_int ((linearPart_cont ν A i).comp (unfold_cont ht Z)) T
  have hu (Z : Trajectory T) := l1_int (renormalized ht ρ D M χ φ i Z)
  have hv := ((hu X).sub (hu Y)).const_mul (χ*rate i)
  simp only [Pi.sub_apply] at hv
  refine ⟨(hi (X-Y)).sub hv,fun t hs => ?_⟩
  have h := (hx.equation i ⟨t,hs⟩).trans (hy.equation i ⟨t,hs⟩).symm
  unfold weakNoise at h
  unfold modeRate cubeDiff
  rw [integral_sub ((hi _).mono_measure (time_le hs.2)) (hv.mono_measure (time_le hs.2)),
    integral_const_mul,integral_sub ((hu X).mono_measure (time_le hs.2))
      ((hu Y).mono_measure (time_le hs.2))]
  simp_rw [unfold_sub,sub_linear,sub_amp]
  rw [integral_sub ((hi X).mono_measure (time_le hs.2)) ((hi Y).mono_measure (time_le hs.2)),
    unfold_at ht X hs,unfold_at ht Y hs,unfold_at ht X (left_mem_Icc.mpr ht),
    unfold_at ht Y (left_mem_Icc.mpr ht)]
  linarith

end Kawasaki.Energy

