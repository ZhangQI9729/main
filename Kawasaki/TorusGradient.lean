import Kawasaki.WavePair

/-! Classical coordinate derivatives of real trigonometric polynomials
and the continuum Dirichlet pairing appearing in e:brconv. -/
open MeasureTheory Finset Real UnitAddTorus
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki

def axisStep (i : Fin 2) (t : ℝ) : Torus := fun j => if j = i then (t : UnitAddCircle) else 0
def gradSymbol (k : Frequency) (i : Fin 2) : ℂ := 2 * angle k i * Complex.I

theorem charT_step (k : Frequency) (i : Fin 2) (t : ℝ) :
    charT k (axisStep i t) = Complex.exp (gradSymbol k i * t) := by
  fin_cases i <;>
    simp only [charT,mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,axisStep,Fin.zero_eta,
      Fin.mk_one,if_true,one_ne_zero,zero_ne_one,if_false,fourier_eval_zero,
      fourier_coe_apply,mul_one,one_mul,gradSymbol,angle] <;>
    congr 1 <;> push_cast <;> ring

theorem torusWave_diff (k : Frequency) (z : ℂ) (v : Torus) (i : Fin 2) :
    HasDerivAt (fun t => torusWave k z (v + axisStep i t))
      (torusWave k (gradSymbol k i*z) v) 0 := by
  have h := (((hasDerivAt_id' ((0:ℝ):ℂ)).const_mul (gradSymbol k i)).cexp.const_mul
    (z * charT k v)).real_of_complex
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,mul_one] at h
  simp only [torusWave,charT_translate,charT_step,← mul_assoc]
  rw [mul_comm (gradSymbol k i) z,mul_assoc z,mul_comm (gradSymbol k i) (charT k v),
    ← mul_assoc]
  exact h

def realTest (s : Finset Frequency) (z : Spectrum) (v : Torus) := (trigSum s z v).re
def testGradient (s : Finset Frequency) (z : Spectrum) (i : Fin 2) (v : Torus) :=
  ∑ k ∈ s, torusWave k (gradSymbol k i * z k) v

theorem testGradient_eq (s : Finset Frequency) (z : Spectrum) (v : Torus) (i : Fin 2) :
    HasDerivAt (fun t => realTest s z (v+axisStep i t)) (testGradient s z i v) 0 := by
  have h := HasDerivAt.sum (u := s) (fun k _ => torusWave_diff k (z k) v i)
  simpa only [realTest,trigSum_eval,Complex.re_sum,testGradient,torusWave,Finset.sum_apply,
    ← Finset.sum_fn] using h

theorem realTest_grid {N : ℕ} (s : Finset Frequency) (z : Spectrum) (x : Grid N) :
    realTest s z (gridPoint x) = gridPoly N s z x := by
  simp only [realTest,trigSum_eval,Complex.re_sum,charT_grid,gridPoly,wave]

theorem wavePair_deriv (k l : Frequency) (z w : ℂ) (i : Fin 2) :
    wavePair k l (gradSymbol k i*z) (gradSymbol l i*w) =
      4 * (angle l i)^2 * wavePair k l z w := by
  have hs : k+l = 0 ↔ k = -l := add_eq_zero_iff_eq_neg
  have hn : angle (-l) i = -angle l i := by
    simp only [angle,coord,Prod.fst_neg,Prod.snd_neg]; split <;> push_cast <;> ring
  unfold wavePair gradSymbol
  simp only [sub_eq_zero,hs]
  by_cases he : k = l
  · rw [if_pos he,if_pos he,he]
    by_cases hz : l = -l
    · have ha : angle l i = 0 := by rw [← hz] at hn; linarith
      simp [ha]
    · simp [hz,Complex.mul_re,Complex.mul_im]; ring
  · rw [if_neg he,if_neg he]
    split
    · rename_i he'; rw [he',hn]; simp [Complex.mul_re,Complex.mul_im]; ring
    · ring

end Kawasaki
