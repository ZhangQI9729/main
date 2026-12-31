import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! §2. A finite-state generator with a finite set of possible marks.
A mark can have rate zero or leave the state unchanged. -/
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section
namespace Kawasaki

structure JumpSystem (S B : Type*) where
  dest : S → B → S
  rate : S → B → ℝ
  nonneg : ∀ x b, 0 ≤ rate x b

namespace JumpSystem
variable {S B : Type*} [Fintype S] [Fintype B] (J : JumpSystem S B)
abbrev Op (E : Type*) [Fintype E] := (E → ℝ) →L[ℝ] (E → ℝ)

def L : Op S := LinearMap.toContinuousLinearMap
  { toFun := fun (f : S → ℝ) x => ∑ b, J.rate x b*(f (J.dest x b)-f x)
    map_add' := by
      intro f g; funext x
      simp only [Pi.add_apply,← sum_add_distrib]
      exact sum_congr rfl fun b _ => by ring
    map_smul' := by
      intro t f; funext x
      simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun b _ => by ring }

theorem L_apply (f : S → ℝ) (x : S) :
    J.L f x = ∑ b, J.rate x b*(f (J.dest x b)-f x) := rfl

theorem L_const (a : ℝ) : J.L (fun _ => a) = 0 := by
  funext x; simp [L_apply]

def bracket (f g : S → ℝ) (x : S) :=
  ∑ b, J.rate x b*(f (J.dest x b)-f x)*(g (J.dest x b)-g x)

theorem bracket_eq (f g : S → ℝ) :
    J.bracket f g = J.L (f*g) - f*J.L g - g*J.L f := by
  funext x
  simp only [bracket,L_apply,Pi.mul_apply,Pi.sub_apply,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun b _ => by ring

def P (t : ℝ) : Op S := NormedSpace.exp (t • J.L)

@[simp] theorem P_zero : J.P 0 = 1 := by simp [P,NormedSpace.exp_zero]

@[simp] theorem P_zero_apply (f : S → ℝ) : J.P 0 f = f := by rw [P_zero]; rfl

theorem P_add (t s : ℝ) : J.P (t+s) = J.P t * J.P s := by
  letI : NormedAlgebra ℚ (Op S) := .restrictScalars ℚ ℝ (Op S)
  rw [P,add_smul,NormedSpace.exp_add_of_commute
    (((Commute.refl J.L).smul_left t).smul_right s)]
  rfl

theorem chapman (t s : ℝ) (f : S → ℝ) : J.P t (J.P s f) = J.P (t+s) f := by
  rw [P_add]; rfl

def evaluation (f : S → ℝ) (x : S) : Op S →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) x).comp (ContinuousLinearMap.apply ℝ (S → ℝ) f)

theorem P_deriv (f : S → ℝ) (x : S) (t : ℝ) :
    HasDerivAt (fun s => J.P s f x) (J.P t (J.L f) x) t :=
  (evaluation f x).hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_exp_smul_const J.L t)

theorem P_deriv' (f : S → ℝ) (x : S) (t : ℝ) :
    HasDerivAt (fun s => J.P s f x) (J.L (J.P t f) x) t :=
  (evaluation f x).hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_exp_smul_const' J.L t)

theorem P_cont (f : S → ℝ) (x : S) : Continuous (fun t => J.P t f x) :=
  continuous_iff_continuousAt.mpr fun t => (J.P_deriv f x t).continuousAt

theorem P_integral (a b : ℝ) (f : S → ℝ) (x : S) :
    ∫ t in a..b, J.P t (J.L f) x = J.P b f x - J.P a f x :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => J.P_deriv f x t)
    ((J.P_cont _ _).intervalIntegrable _ _)

theorem P_const (t a : ℝ) : J.P t (fun _ => a) = fun _ => a := by
  funext x
  have h := J.P_integral 0 t (fun _ => a) x
  simp only [L_const,map_zero,Pi.zero_apply,intervalIntegral.integral_zero,P_zero_apply] at h
  exact sub_eq_zero.mp h.symm

end JumpSystem
end Kawasaki
