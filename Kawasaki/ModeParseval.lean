import Kawasaki.ModePolynomial
import Kawasaki.SquareSeries

/-! Parseval for the sharp Wick energy including its deterministic mean. -/
open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate NNReal ENNReal
noncomputable section
namespace Kawasaki
variable {D a d ν A M : ℝ} {k : Frequency} {i : RealMode}
namespace RealMode

theorem int_of_cont {F : Torus → ℝ} (h : Continuous F) : Integrable F haarTorus :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem series_mean (S : Finset RealMode) (x : RealMode → ℝ) :
    ∫ v, series S x v ∂haarTorus = 0 := by
  unfold series
  rw [integral_finset_sum]
  · simp only [integral_const_mul,mean,mul_zero,Finset.sum_const_zero]
  · exact fun i _ => int_of_cont (continuous_const.mul (torusWave_cont _ _))

theorem series_coeff (S : Finset RealMode) (x : RealMode → ℝ) (hi : i ∈ S) :
    ∫ v, series S x v * value i v ∂haarTorus = x i := by
  simp only [series,Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum]
  · simp [integral_const_mul,orthonormal,hi]
  · exact fun _ _ => int_of_cont (continuous_const.mul
      ((torusWave_cont _ _).mul (torusWave_cont _ _)))

theorem series_sq (S : Finset RealMode) (x : RealMode → ℝ) :
    ∫ v, series S x v ^ 2 ∂haarTorus = ∑ i ∈ S, x i ^ 2 := by
  have he (v : Torus) : series S x v ^ 2 = ∑ i ∈ S, x i * (series S x v * value i v) := by
    simp only [sq,series,Finset.mul_sum,mul_left_comm]
  simp_rw [he]
  rw [integral_finset_sum]
  · exact Finset.sum_congr rfl fun i hi => by rw [integral_const_mul,series_coeff S x hi,sq]
  · exact fun _ _ => int_of_cont (continuous_const.mul ((series_cont _ _).mul (torusWave_cont _ _)))

def sharpEnergy (D : ℝ) (m J : ℕ) (u : Spectrum) : ℝ :=
  ∫ v, H m (trigSum (disk J) u v).re (counterterm D J) ∂haarTorus

theorem sharp_two (D M : ℝ) (J : ℕ) (x : RealMode → ℝ) :
    sharpEnergy D 2 J (assemble M x) =
      M^2 + Quadratic.square (weight D) (cut J) x := by
  have he (v : Torus) :
      H 2 (trigSum (disk J) (assemble M x) v).re (counterterm D J) =
      (M^2-counterterm D J) + 2*M*series (cut J) x v + series (cut J) x v^2 := by
    rw [H_two,projection,Complex.ofReal_re]; ring
  have hi := int_of_cont ((series_cont (cut J) x).pow 2)
  have hj := (int_of_cont (series_cont (cut J) x)).const_mul (2*M)
  simp_rw [sharpEnergy,he]
  rw [integral_add (f := fun v => M^2-counterterm D J + 2*M*series (cut J) x v) ((integrable_const (M^2-counterterm D J)).add hj) hi,integral_add (integrable_const _) hj,
    integral_const_mul,series_mean,integral_const,probReal_univ,one_smul,series_sq,
    counterterm_eq,Quadratic.square,Finset.sum_sub_distrib]
  ring

end RealMode
end Kawasaki
