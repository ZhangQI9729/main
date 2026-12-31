import Kawasaki.RadiusProjection

/-! Exact relation to the lattice Fourier multipliers and Hermite powers before the lattice limit. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

variable {b : Bool} {r : ℕ → ℝ}

def gridAt (ρ : Plane → ℝ) (b : Bool) (R : ℝ) (f : Grid N → ℝ) (x : Grid N) :=
  (gridOp (radiusMask ρ b R) (fun y => (f y : ℂ)) x).re

def gridPowerAt (ρ : Plane → ℝ) (D : ℝ) (m : ℕ) (b : Bool) (R : ℝ)
    (f : Grid N → ℝ) (x : Grid N) := H m (gridAt ρ b R f x) (varianceAt ρ D b R)

theorem gridAt_eq (H : Cutoff ρ) (b : Bool) (hR : 0 < R) (f : Grid N → ℝ) (x : Grid N) :
    (gridAt ρ b R f x : ℂ) =
      cutAt ρ b R (fourierT (extension (fun y => (f y : ℂ)))) (gridPoint x) := by
  let u := fourierT (extension (fun y => (f y : ℂ)))
  let v : Spectrum := fun k => (radiusMask ρ b R k : ℂ)*u k
  have hr : RealSpectrum v := by
    intro k
    have hu : RealSpectrum u := extension_real f
    simp only [v,radiusMask,freqLen_neg,H.cut_neg,hu k,map_mul,Complex.conj_ofReal]
  have he : extension (gridOp (radiusMask ρ b R) (fun y => (f y : ℂ))) =
      trigSum (freqBox ⌈2*R⌉₊) v := by
    apply fourierT_injective
    have hc : covers (freqBox ⌈2*R⌉₊) v :=
      fun k hk => by simp [v,radius_support H b hR k hk]
    rw [fourierT_trig hc]
    funext k
    exact gridOp_ext_coeff _ _ _
  have hg := congrArg (fun g : C(Torus,ℂ) => g (gridPoint x)) he
  dsimp only at hg
  rw [extension_restrict] at hg
  rw [gridAt,hg]
  exact hr.real _ _

theorem radius_grid (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (b : Bool) (hR : 0 < R)
    (hn : m*⌈2*R⌉₊ ≤ N) (f : Grid N → ℝ) :
    powerAt H s D m b R (Kawasaki.coeff H (-1) (extendField H (-1) f)) =
      extendField H s (gridPowerAt ρ D m b R f) := by
  let u := fourierT (extension (fun y => (f y : ℂ)))
  have he : (fun x => (gridPowerAt ρ D m b R f x : ℂ)) =
      fun x : Grid N => polynomialAt ρ D m b R u (gridPoint x) :=
    funext fun x => hermiteT_real (gridAt_eq H b hR f x) m _
  apply coeff_injective H s
  rw [powerAt_coeff,extendField_fourier,extendField_fourier,he,
    grid_exact_reconstruct hn (powerAt_support _ _ _ _ _ _)]

end Chaos

end Kawasaki

