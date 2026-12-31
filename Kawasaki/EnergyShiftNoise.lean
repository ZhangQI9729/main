import Kawasaki.EnergyShiftCutoff

/-! Cancellation of the common noise in the weak equation. -/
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

theorem LinearReference.weak (hz : LinearReference ht H M ν w Z) (i : RealMode)
    (s : Window T) : weakNoise ht ν 0 0 i s Z 0 = w i s := by
  obtain ⟨P,hp,hm,he,h⟩ := hz
  have ho := (weakNoise_obs ht (Ready.linear (D := 0) (φ := id) hp hm)
    he ν 0 i s).trans (h i s)
  simpa only [weakNoise,zero_mul,add_zero] using ho

def forcing (ht : 0 ≤ T) (A : ℝ) (i : RealMode) (s : Window T) (Z : Trajectory T) :=
  A*rate i*(∫ t, amplitudes (unfoldPath ht Z t) i ∂timeLaw s)

theorem weakNoise_split (ht : 0 ≤ T) (ν A χ : ℝ) (i : RealMode) (s : Window T)
    (Y Z : Trajectory T) (U : Lp ℝ 1 (timeLaw T)) :
    weakNoise ht ν A χ i s (Y+Z) U =
      weakNoise ht ν A χ i s Y U + weakNoise ht ν 0 0 i s Z 0 - forcing ht A i s Z := by
  have h (t : ℝ) : linearPart ν A i (unfoldPath ht (Y+Z) t) =
      linearPart ν A i (unfoldPath ht Y t) + linearPart ν 0 i (unfoldPath ht Z t) +
        A*rate i*amplitudes (unfoldPath ht Z t) i := by
    simp only [linearPart,unfoldPath,ContinuousMap.add_apply,amplitudes_add]
    ring
  have hY := time_int ((linearPart_cont ν A i).comp (unfold_cont ht Y)) (s:ℝ)
  have hZ := time_int ((linearPart_cont ν 0 i).comp (unfold_cont ht Z)) (s:ℝ)
  have hF := (time_int (((continuous_apply i).comp amplitudes_cont).comp
    (unfold_cont ht Z)) (s:ℝ)).const_mul (A*rate i)
  simp only [weakNoise,forcing,h,ContinuousMap.add_apply,amplitudes_add]
  erw [integral_add (hY.add hZ) hF,integral_add hY hZ,integral_const_mul]
  simp only [Function.comp_apply]
  ring

end Kawasaki.Energy

