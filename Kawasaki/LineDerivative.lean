import Kawasaki.LineLimit

/-! Logarithmic derivative including the inverse Gaussian variance. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {J Ω : Type} [DecidableEq J] {u : J → ℝ} {i : J} {s t a b v : ℝ}
    {F G : (J → ℝ) → ℝ}
variable {V : (J → ℝ) → ℝ} {A : ℕ → (J → ℝ) → ℝ}


def grad (u : J → ℝ) (i : J) (V : (J → ℝ) → ℝ) (x : J → ℝ) :=
  x i/u i - first (line V i x)

def slicePotential (u : J → ℝ) (i : J) (V : (J → ℝ) → ℝ) (x : J → ℝ) (t : ℝ) :=
  interpolate (line V i x) t - (x i + t)^2/(2*u i)

def sliceSlope (u : J → ℝ) (i : J) (V : (J → ℝ) → ℝ) (x : J → ℝ) (t : ℝ) :=
  slope (line V i x) t - (x i + t)/u i

theorem line_meas (hv : Measurable V) (i : J) (t : ℝ) :
    Measurable (fun x => line V i x t) := hv.comp (shift_meas i t)

theorem grad_meas (hv : Measurable V) (u : J → ℝ) (i : J) :
    Measurable (grad u i V) := by
  have hh (t : ℝ) : Measurable (fun x => line V i x t) := line_meas hv i t
  unfold grad first
  fun_prop

theorem slice_deriv (u : J → ℝ) (i : J) (V : (J → ℝ) → ℝ) (x : J → ℝ) (t : ℝ) :
    HasDerivAt (slicePotential u i V x) (sliceSlope u i V x t) t := by
  have ha := ((((hasDerivAt_id' t).const_add (x i)).pow 2).div_const (2*u i))
  convert (interp_deriv (line V i x) t).sub ha using 1
  simp only [sliceSlope,Nat.cast_ofNat,mul_one]
  ring

theorem along_of_quartic (hu : 0 < u i) (hv : Measurable V)
    (h : ∀ᵐ x ∂product u, Tendsto (fun n => A n x) atTop (𝓝 (V x)))
    (hp : ∀ᶠ n in atTop, ∀ x, Quartic (line (A n) i x)) :
    Along u i V (grad u i V) (slicePotential u i V) (sliceSlope u i V) where
  cont x := by unfold sliceSlope slope; fun_prop
  joint := by
    have hh (t : ℝ) : Measurable (fun z : (J → ℝ) × ℝ => line V i z.1 t) :=
      (line_meas hv i t).comp measurable_fst
    unfold sliceSlope slope first second third fourth
    fun_prop
  deriv := slice_deriv _ _ _
  value t := by
    filter_upwards [line_exact hu h hp t] with x hx
    rw [slicePotential,hx,line]
  slope t := by
    filter_upwards [line_slope hu h hp t] with x hx
    rw [sliceSlope,hx,grad,shift_self]
    ring

end Kawasaki.Reversal

