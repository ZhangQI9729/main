import Kawasaki.InvariantConstant

/-! Five evaluations determine the polynomial restriction of the
logarithmic Gibbs weight to a coordinate line. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {f g : ℝ → ℝ} {a b c d e t : ℝ}


def Quartic (f : ℝ → ℝ) : Prop :=
  ∃ a b c d e : ℝ, ∀ t, f t = a+b*t+c*t^2+d*t^3+e*t^4

theorem Quartic.lin (hf : Quartic f) (hg : Quartic g) (r q : ℝ) :
    Quartic (fun t => r*f t - q*g t) := by
  obtain ⟨a,b,c,d,e,h⟩ := hf
  obtain ⟨a',b',c',d',e',h'⟩ := hg
  exact ⟨r*a-q*a',r*b-q*b',r*c-q*c',r*d-q*d',r*e-q*e',fun t => by simp only [h,h']; ring⟩

def first (f : ℝ → ℝ) := (f (-2) - 8*f (-1) + 8*f 1 - f 2)/12
def second (f : ℝ → ℝ) := (-f 2+16*f 1-30*f 0+16*f (-1)-f (-2))/24
def third (f : ℝ → ℝ) := (f 2-2*f 1+2*f (-1)-f (-2))/12
def fourth (f : ℝ → ℝ) := (f 2-4*f 1+6*f 0-4*f (-1)+f (-2))/24

def interpolate (f : ℝ → ℝ) (t : ℝ) :=
  f 0 + first f*t + second f*t^2 + third f*t^3 + fourth f*t^4

def slope (f : ℝ → ℝ) (t : ℝ) :=
  first f + second f*(2*t) + third f*(3*t^2) + fourth f*(4*t^3)

theorem interp_deriv (f : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (interpolate f) (slope f t) t := by
  have h := hasDerivAt_id' t
  have hh := ((((hasDerivAt_const t (f 0)).add (h.const_mul (first f))).add
    ((h.pow 2).const_mul (second f))).add ((h.pow 3).const_mul (third f))).add
      ((h.pow 4).const_mul (fourth f))
  convert hh using 1
  simp [slope]

theorem first_polynomial (h : ∀ t, f t = a+b*t+c*t^2+d*t^3+e*t^4) : first f = b := by
  simp only [first,h]; ring

theorem Quartic.exact (hf : Quartic f) (t : ℝ) : interpolate f t = f t := by
  obtain ⟨a,b,c,d,e,h⟩ := hf
  simp only [interpolate,first_polynomial h,second,third,fourth,h]; ring

theorem slope_shift (f : ℝ → ℝ) (t : ℝ) :
    slope f t = first (fun s => interpolate f (s+t)) := by
  simp only [slope,first,interpolate]
  ring

theorem first_lin (f g : ℝ → ℝ) (r q : ℝ) :
    first (fun t => r*f t - q*g t) = r*first f - q*first g := by
  unfold first; ring

end Kawasaki.Reversal

