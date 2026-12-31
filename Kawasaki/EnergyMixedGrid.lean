import Kawasaki.EnergyMixedMode

/-! Exact quadrature for a projected pair acting on a smoothed rough path. -/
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

def mixedGrid (ρ : Plane → ℝ) (M L : ℝ) (m J : ℕ) (i : RealMode) (p q : Phase)
    (z : Rough H) := dot (testWave J i * nodes ρ m (quadN J) (spectrum M p) *
      nodes ρ m (quadN J) (spectrum L q)) (valGrid J (quadN J) z)

theorem dot_three (e u v w : Grid N → ℝ) : dot (e*u*v) w = dot e (u*v*w) := by
  simp only [dot,gridPair,Pi.mul_apply,mul_assoc]

theorem mixedGrid_eq (hm : m ≤ J) (hJ : 0 < J) (hi : i ∈ cut (2*J))
    (hz : RealSpectrum (data z)) (M L : ℝ) (p q : Phase) :
    mixedGrid ρ M L m J i p q z = mixedAt ρ M L m i p q (data (approx J z)) := by
  let F := lowPass ρ J (data z)
  let U := projectedField ρ M m p
  let V := projectedField ρ L m q
  have hf : data (approx J z) = fourierT F := by
    rw [← spec_val hJ (le_refl (2*J)) hz]
    exact nodes_wick H hz (m := 1) (by omega) 0
  have hs : covers (freqBox (2*m+2*m+2*J)) (fourierT (U*V*F)) :=
    ((projected_covers _ _ _ _).mul (projected_covers _ _ _ _)).mul
      (by simpa only [mul_one] using cutoffWick_support ρ 1 J 0 (data z))
  have hx : cx (nodes ρ m (quadN J) (spectrum M p) * nodes ρ m (quadN J) (spectrum L q) *
      valGrid J (quadN J) z) = fun j => (U*V*F) (gridPoint j) := by
    funext j
    simp only [cx,Pi.mul_apply,Complex.ofReal_mul,nodes,valGrid,ContinuousMap.mul_apply,U,V,F,projectedField,lowPass]
    rw [((spectrum_real M p).cut H m).real,((spectrum_real L q).cut H m).real,(hz.cut H J).real]
  rw [mixedGrid,dot_three,testWave_dot hi,hf,mixedAt_test,spec,hx,
    grid_exact_reconstruct (by unfold quadN; omega : 2*m+2*m+2*J ≤ quadN J) hs]

end Kawasaki.Energy

