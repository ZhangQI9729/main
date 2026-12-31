import Kawasaki.EnergyLinearBalance
import Kawasaki.MildFreePath

/-! Variation of constants with a nonzero initial value, read directly from the common driving coordinates. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}

variable {ht : 0 ≤ T} {w : Noise T} {X Y Z : Trajectory T} {p : Phase} {q : Frequency}
  {b : ℝ} {U F L : ℝ → ℝ}

theorem Changes.duhamel (h : Changes T U L) (ht : t ∈ Icc 0 T)
    (hl : ∀ r, L r = -(b*U r) - a*F r) :
    U t = exp (-b*t) * U 0 - a * ∫ r, relax b t r * F r ∂timeLaw t := by
  have he : Changes T (relax b t) (fun s => b * relax b t s) := by
    refine ⟨time_int (continuous_const.mul (relax_cont _ _)) _,fun s hs => ?_⟩
    rw [timeLaw,← intervalIntegral.integral_of_le hs.1,relax_primitive]
    ring
  have hh := (he.mul h (ht.1.trans ht.2)).eq t ht
  have hd : (fun r => b * relax b t r * U r + relax b t r * L r) =
      (fun r => -a * (relax b t r * F r)) := by
    funext r
    rw [hl r]
    ring
  rw [hd,show relax b t t = 1 by simp [relax],one_mul,integral_const_mul,
    show relax b t 0 = exp (-b*t) by simp [relax],neg_mul a,← sub_eq_add_neg] at hh
  exact hh

theorem SameIncrements.mild_mode (h : SameIncrements ν A χ T x y f)
    (hx : Ready M D χ T φ x f) (hy : Ready M D 0 T φ y 0)
    (hs : t ∈ Icc 0 T) (i : RealMode) :
    read (data (x t-y t)) i = exp (-(ν*rate i^2)*t) * read (data (x 0-y 0)) i -
      rate i * ∫ r, relax (ν*rate i^2) t r * read (body χ A (x r) (f r)) i ∂timeLaw t := by
  have hu := hx.velocity_int ν A i
  have hv := hy.velocity_int ν 0 i
  simp only [Pi.zero_apply] at hv
  have hh : Changes T (fun r => read (data (x r-y r)) i) (fun r =>
      velocity ν A χ i (x r) (f r) - velocity ν 0 0 i (y r) 0) := by
    refine ⟨hu.sub hv,fun r hr => ?_⟩
    have he := h i r hr
    rw [obs,obs,intervalIntegral.integral_of_le hr.1,intervalIntegral.integral_of_le hr.1] at he
    rw [integral_sub (hu.mono_measure (time_le hr.2)) (hv.mono_measure (time_le hr.2)),
      data_sub,data_sub,read_sub,read_sub]
    unfold data timeLaw
    simp only [Comparison.mode,Pi.zero_apply] at he
    linarith
  exact hh.duhamel hs (fun r => by
    rw [velocity,velocity_mode,data_sub,read_sub]
    unfold data Comparison.mode
    ring)

end Kawasaki.Energy

