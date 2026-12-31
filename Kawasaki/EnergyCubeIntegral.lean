import Kawasaki.EnergyMixedTime
import Mathlib.MeasureTheory.Function.Holder

/-! The ordinary cubic paired with a Fourier mode as a continuous functional of L⁴. -/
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

local instance : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num

def wave4 (i : RealMode) : Space4 :=
  ContinuousMap.toLp 4 haarTorus ℝ (⟨value i,torusWave_cont _ _⟩ : C(Torus,ℝ))

def times4 := (ContinuousLinearMap.mul ℝ ℝ).holderL haarTorus 4 4 2
def pair2 := (ContinuousLinearMap.mul ℝ ℝ).lpPairing haarTorus 2 2

def cubeOn (i : RealMode) (f : Space4) := pair2 (times4 f f) (times4 f (wave4 i))

theorem cubeOn_cont (i : RealMode) : Continuous (cubeOn i) :=
  (pair2.continuous.comp (times4.continuous.clm_apply continuous_id)).clm_apply
    (times4.continuous.clm_apply continuous_const)

theorem cubeOn_eq (i : RealMode) (f : Space4) : cubeOn i f =
    ∫ v, f v ^ 3 * value i v ∂haarTorus := by
  rw [cubeOn,pair2,ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  have hm (g h : Space4) : ⇑(times4 g h) =ᵐ[haarTorus] fun v => g v * h v :=
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) g h
  have he : ⇑(wave4 i) =ᵐ[haarTorus] value i :=
    ContinuousMap.coeFn_toLp haarTorus (⟨value i,torusWave_cont _ _⟩ : C(Torus,ℝ))
  filter_upwards [hm f f,hm f (wave4 i),he] with v hv hz hy
  rw [hv,hz,hy,ContinuousLinearMap.mul_apply']
  ring

end Kawasaki.Energy

