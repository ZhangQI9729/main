import Kawasaki.EnergyL1

/-! From the energy defect to convergence to the specified Wick mode. -/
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
variable {F G : ℝ → ℝ} {P Q : ℝ → Rough H} {U V : Lp ℝ 1 (timeLaw T)}

def modeWeight (i : RealMode) := ‖phase i.2‖*coefficientCost roughOrder (-i.1.val)

theorem modeWeight_nn (i : RealMode) : 0 ≤ modeWeight i :=
  mul_nonneg (norm_nonneg _) (coefficientCost_nonneg _ _)

theorem mode_abs (i : RealMode) (f : Rough H) : |Comparison.mode i f| ≤ modeWeight i * ‖f‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,modeWeight,mul_assoc]
  exact mul_le_mul_of_nonneg_left (coeff_norm _ _ _ _) (norm_nonneg _)

theorem mode_error (hi : i ∈ cut J) (hJ : 0 < J) (D : ℝ) (x v : Rough H) :
    |Comparison.mode i (wickAt D 3 J x) - Comparison.mode i v| ≤
      modeWeight i * ‖remainder D J x v‖ := by
  have he : Comparison.mode i (approx J v) = Comparison.mode i v := by
    rw [Comparison.mode,approx,smooth_coeff _ _ (by positivity : 0 < (J:ℝ)),
      row_read H,row,filterMode,H.one (by positivity : 0 < (J:ℝ)) (mem_cut.mp hi),one_mul]
    rfl
  have hh := mode_abs i (remainder D J x v)
  rw [show Comparison.mode i (remainder D J x v) = Comparison.mode i v -
      Comparison.mode i (wickAt D 3 J x) by
    rw [← he]
    simp only [remainder,Comparison.mode,coeff_sub,read_sub]] at hh
  rwa [abs_sub_comm]

theorem Ready.mode_int (h : Ready M D χ T φ P Q) (i : RealMode) :
    Integrable (fun t => Comparison.mode i (Q t)) (timeLaw T) :=
  ((coeff_int h.cube (-i.1.val)).const_mul (phase i.2)).re

theorem int_norm_bound {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : MemLp f 2 (timeLaw T)) (ht : 0 ≤ T) :
    (∫ t, ‖f t‖ ∂timeLaw T) ≤ √(∫ t, ‖f t‖^2 ∂timeLaw T) * √T := by
  have hh := real_cauchy hf.norm (memLp_const (1:ℝ))
  simpa only [Pi.one_apply,abs_one,abs_norm,mul_one,one_pow,time_const ht] using hh

end Kawasaki.Energy

