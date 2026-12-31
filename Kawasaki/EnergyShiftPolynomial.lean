import Kawasaki.EnergyLinearStarts

/-! The shifted Hermite polynomial, before applying any limit. -/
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

theorem amplitudes_add (p q : Phase) (i : RealMode) :
    amplitudes (p+q) i = amplitudes p i + amplitudes q i := by
  simp [amplitudes,mul_add]

theorem spectrum_split (M : ℝ) (p q : Phase) :
    spectrum M (p+q) = spectrum M p + spectrum 0 q := by
  have h (k : HalfWave) : pairValue (amplitudes (p+q)) k =
      pairValue (amplitudes p) k + pairValue (amplitudes q) k := by
    simp only [pairValue,amplitudes_add,add_div,Complex.ofReal_add]
    ring
  funext k
  simp only [spectrum,assemble,Pi.add_apply]
  split
  · exact h _
  split
  · rw [h,map_add]
  simp

theorem lowPass_split (ρ : Plane → ℝ) (r : ℝ) (u v : Spectrum) :
    lowPass ρ r (u+v) = lowPass ρ r u + lowPass ρ r v := by
  ext1 t
  simp only [lowPass,ContinuousMap.add_apply,trigSum_eval,cutSpectrum,Pi.add_apply,
    mul_add,add_mul,Finset.sum_add_distrib]

def shiftedPolynomial (C : ℝ) (v z : C(Torus,ℂ)) :=
  v^3 + 3*v^2*z + 3*v*hermiteT 2 z C + hermiteT 3 z C

theorem shiftedPolynomial_eq (C : ℝ) (v z : C(Torus,ℂ)) :
    shiftedPolynomial C v z = hermiteT 3 (v+z) C := by
  ext1 t
  simp [shiftedPolynomial,hermiteT]
  have h : (3 : C(Torus,ℂ)) t = (3:ℂ) := rfl
  rw [h]; ring

end Kawasaki.Energy

