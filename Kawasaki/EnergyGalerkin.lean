import Kawasaki.EnergySharpNoise

/-! Sharp spectral Galerkin equations and their shifted form in the retained Fourier modes. -/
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

def sharpCube (ρ : Plane → ℝ) (D M : ℝ) (n : ℕ) (i : RealMode) (p : Phase) :=
  RealMode.read (fourierT (Chaos.wickPoly ρ D 3 true n (spectrum M p))) i

theorem sharpCube_eq (H : Cutoff ρ) (hn : 0 < n) (hp : InBand n p) (D M : ℝ) (i : RealMode) :
    sharpCube ρ D M n i p = cubicAt ρ (matched ρ D n) M (2*n) i p := by
  rw [sharpCube,← disk_power H hn,hp.disk_eq,cubicAt]

theorem sharpCube_cont (H : Cutoff ρ) (hn : 0 < n) (D M : ℝ) (i : RealMode) :
    Continuous (sharpCube ρ D M n i) := by
  have he : sharpCube ρ D M n i = cubicAt ρ (matched ρ D n) M (2*n) i ∘ diskPhase n := by
    funext p
    rw [sharpCube,← disk_power H hn]
    rfl
  rw [he]
  exact (cubicAt_cont _ _ _ _ _).comp (diskPhase_cont _)

structure Galerkin (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M ν A χ : ℝ) (n : ℕ)
    (p : Phase) (w : Noise T) (X : Trajectory T) : Prop where
  band : ∀ t, InBand n (X t)
  start : X ⟨0,le_rfl,ht⟩ = diskPhase n p
  equation : ∀ i ∈ cut n, ∀ s : Window T,
    weakNoise ht ν A 0 i s X 0 +
      χ*rate i*(∫ t, sharpCube ρ D M n i (unfoldPath ht X t) ∂timeLaw s) = w i s

def galSpeed (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M ν A χ : ℝ) (n : ℕ)
    (X Q : Trajectory T) (i : RealMode) (t : ℝ) :=
  linearPart ν A i (unfoldPath ht X t) + A*rate i*amplitudes (unfoldPath ht Q t) i -
    χ*rate i*sharpCube ρ D M n i (unfoldPath ht (X+Q) t)

structure ProjectedShift (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M ν A χ : ℝ) (n : ℕ)
    (p : Phase) (Z X : Trajectory T) : Prop where
  band : ∀ t, InBand n (X t)
  start : X ⟨0,le_rfl,ht⟩ = diskPhase n p - diskPath n Z ⟨0,le_rfl,ht⟩
  equation : ∀ i ∈ cut n, Changes T (fun t => amplitudes (unfoldPath ht X t) i)
    (galSpeed ht ρ D M ν A χ n X (diskPath n Z) i)

theorem disk_amp (hi : i ∈ cut n) (p : Phase) :
    amplitudes (diskPhase n p) i = amplitudes p i := by
  rw [amplitudes,amplitudes,diskPhase_keep hi]

theorem LinearReference.disk_weak (hz : LinearReference ht H M ν w Z)
    (hi : i ∈ cut n) (s : Window T) :
    weakNoise ht ν 0 0 i s (diskPath n Z) 0 = w i s := by
  rw [← hz.weak i s]
  simp only [weakNoise,linearPart,unfoldPath,diskPath,ContinuousMap.coe_mk,
    Function.comp_apply,disk_amp hi]

end Kawasaki.Energy

