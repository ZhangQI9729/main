import Kawasaki.LineDerivative
import Kawasaki.IntegratedPower

/-! The first variation of the fourth Wick energy before removing
the sharp cutoff. All coefficients are integrated on the torus. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Reversal
open RealMode Quadratic
variable {ρ : Plane → ℝ} {D M s a d ν A χ r q : ℝ} {J n : ℕ} {i : RealMode}


theorem series_shift (x : RealMode → ℝ) (hi : i ∈ cut J) (t : ℝ) (v : Torus) :
    series (cut J) (shift i t x) v = series (cut J) x v + t * value i v := by
  simp [series,shift,add_mul,Finset.sum_add_distrib,ite_mul,hi]

theorem integrate_four {a b c d e : Torus → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (he : Continuous e) (t : ℝ) :
    (∫ v, a v + b v*t + c v*t^2 + d v*t^3 + e v*t^4 ∂haarTorus) =
    (∫ v, a v ∂haarTorus) + (∫ v, b v ∂haarTorus)*t + (∫ v, c v ∂haarTorus)*t^2 +
      (∫ v, d v ∂haarTorus)*t^3 + (∫ v, e v ∂haarTorus)*t^4 := by
  have ia := int_of_cont ha
  have ib := (int_of_cont hb).mul_const t
  have ic := (int_of_cont hc).mul_const (t^2)
  have id := (int_of_cont hd).mul_const (t^3)
  have ie := (int_of_cont he).mul_const (t^4)
  rw [integral_add (f := fun v => a v+b v*t+c v*t^2+d v*t^3) (((ia.add ib).add ic).add id) ie,
    integral_add (f := fun v => a v+b v*t+c v*t^2) ((ia.add ib).add ic) id,integral_add (f := fun v => a v+b v*t) (ia.add ib) ic,integral_add ia ib]
  simp only [integral_mul_const]

theorem expand_four {X Y : Torus → ℝ} (hx : Continuous X) (hy : Continuous Y) (C : ℝ) :
    ∃ a c d e : ℝ, ∀ t : ℝ,
    (∫ v, H 4 (X v+t*Y v) C ∂haarTorus) = a +
      (4*∫ v, H 3 (X v) C * Y v ∂haarTorus)*t + c*t^2 + d*t^3 + e*t^4 := by
  let A := fun v => H 4 (X v) C
  let B := fun v => 4*(H 3 (X v) C * Y v)
  let R := fun v => 6*H 2 (X v) C*Y v^2
  let S := fun v => 4*X v*Y v^3
  let T := fun v => Y v^4
  have hi := integrate_four (a := A) (b := B) (c := R) (d := S) (e := T)
    (by simp only [A,H_four]; fun_prop) (by simp only [B,H_three]; fun_prop)
    (by simp only [R,H_two]; fun_prop) (by unfold S; fun_prop) (by unfold T; fun_prop)
  refine ⟨∫ v, A v ∂haarTorus,∫ v, R v ∂haarTorus,∫ v, S v ∂haarTorus,
    ∫ v, T v ∂haarTorus,fun t => ?_⟩
  have he (v : Torus) : H 4 (X v+t*Y v) C =
      A v + B v*t + R v*t^2 + S v*t^3 + T v*t^4 := by
    simp only [A,B,R,S,T,H_four,H_three,H_two]; ring
  simp_rw [he,hi]
  rw [show (∫ v, B v ∂haarTorus) = _ from integral_const_mul 4
    (fun v => H 3 (X v) C * Y v)]

end Kawasaki.Reversal

