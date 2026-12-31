import Kawasaki.EnergyLinearMode

/-! Projected H⁻¹ balance for a regular solution and a linear convolution with identical increments. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}
variable {ht : 0 ≤ T} {w : Noise T} {X Y Z : Trajectory T} {p : Phase}

def SameIncrements (ν A χ T : ℝ) (x y f : ℝ → Rough H) :=
  ∀ i t, t ∈ Icc 0 T → obs ν A χ i x f t = obs ν 0 0 i y 0 t

theorem SameIncrements.component (h : SameIncrements ν A χ T x y f)
    (hx : Ready M D χ T φ x f) (hy : Ready M D 0 T φ y 0) (J : ℕ) (i : RealMode) :
    Changes T (fun t => project J (x t-y t) i)
      (fun t => linearSlope ν A χ J i (x t) (y t) (f t)) := by
  have hi := hx.velocity_int ν A i
  have hj := hy.velocity_int ν 0 i
  refine ⟨(hi.sub hj).const_mul _,fun t ht => ?_⟩
  have he := h i t ht
  rw [obs,obs,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1] at he
  have hm := time_le ht.2
  simp only [linearSlope,project_sub,Pi.sub_apply]
  simp only [project_eq]
  erw [integral_const_mul,integral_sub (hi.mono_measure hm) (hj.mono_measure hm)]
  unfold timeLaw at *
  linear_combination filterMode ρ J i * he

theorem SameIncrements.balance (h : SameIncrements ν A χ T x y f) (ht : 0 ≤ T)
    (hx : Ready M D χ T φ x f) (hy : Ready M D 0 T φ y 0) (J : ℕ) :
    Changes T (fun t => mSq J (x t-y t))
      (fun t => linearFlux ν A χ J (x t) (y t) (f t)) :=
  Changes.sum (cut (2*J)) fun i => (h.component hx hy J i).square ht (rate i)

end Kawasaki.Energy

