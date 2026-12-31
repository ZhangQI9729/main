import Kawasaki.FrequencyBoxes
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! §2. The continuous torus, Haar probability and the grid restriction.
The two components of an integer pair are indexed by Fin 2. -/
open MeasureTheory UnitAddTorus Finset Real
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki

abbrev Torus := UnitAddTorus (Fin 2)
abbrev Spectrum := Frequency → ℂ

def haarTorus : Measure Torus :=
  Measure.pi (fun _ : Fin 2 => (AddCircle.haarAddCircle : Measure UnitAddCircle))

instance : IsProbabilityMeasure haarTorus := by unfold haarTorus; infer_instance

def charT (k : Frequency) : C(Torus,ℂ) := mFourier (coord k)

@[simp] theorem charT_norm (k : Frequency) : ‖charT k‖ = 1 := mFourier_norm

@[simp] theorem charT_abs (k : Frequency) (v : Torus) : ‖charT k v‖ = 1 := by
  simp only [charT, mFourier, ContinuousMap.coe_mk, fourier_apply,
    norm_prod, Circle.norm_coe, prod_const_one]

@[simp] theorem charT_zero : charT 0 = 1 := by
  rw [charT, show coord 0 = 0 by ext i; simp [coord], mFourier_zero]

@[simp] theorem charT_neg (k : Frequency) (v : Torus) : charT (-k) v = conj (charT k v) := by
  rw [charT, show coord (-k) = -coord k by ext i; simp [coord, apply_ite Neg.neg],
    mFourier_neg]; rfl

theorem charT_add (k l : Frequency) (v : Torus) :
    charT (k+l) v = charT k v * charT l v := by
  have h : coord (k+l) = coord k + coord l := by
    ext i; simp only [coord, Pi.add_apply, Prod.fst_add, Prod.snd_add]; split <;> rfl
  rw [charT,h,mFourier_add]; rfl

theorem coord_injective : Function.Injective coord := by
  intro k l h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

theorem charT_orthogonal (k l : Frequency) :
    ∫ v : Torus, charT k v * conj (charT l v) ∂haarTorus = if k = l then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp orthonormal_mFourier) (coord l) (coord k)
  simp only [mFourierLp, ContinuousMap.inner_toLp, coord_injective.eq_iff, eq_comm (a := l)] at h
  exact h

variable {N : ℕ}

def gridPoint (x : Grid N) : Torus :=
  fun i => ((mesh N * (coord (centered x) i : ℝ) : ℝ) : UnitAddCircle)

theorem charT_grid (k : Frequency) (x : Grid N) :
    charT k (gridPoint x) = mode (index N k) x := by
  conv_rhs => rw [← centered_cast x, mode_formula]
  simp only [charT, mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, gridPoint,
    fourier_coe_apply, coord, if_true, one_ne_zero, if_false, ← Complex.exp_add]
  congr 1
  unfold mesh
  push_cast
  ring

def trigSum (s : Finset Frequency) (u : Spectrum) : C(Torus,ℂ) :=
  ∑ k ∈ s, (u k) • charT k

@[simp] theorem trigSum_eval (s : Finset Frequency) (u : Spectrum) (v : Torus) :
    trigSum s u v = ∑ k ∈ s, u k * charT k v := by
  simp only [trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]

def fourierT (f : C(Torus,ℂ)) (k : Frequency) :=
  ∫ v : Torus, f v * conj (charT k v) ∂haarTorus

theorem fourierT_le (f : C(Torus,ℂ)) (k : Frequency) : ‖fourierT f k‖ ≤ ‖f‖ := by
  apply (norm_integral_le_of_norm_le_const (C := ‖f‖) ?_).trans
  · simp
  exact ae_of_all _ fun v => by simpa using f.norm_coe_le_norm v

theorem fourierT_sum (s : Finset Frequency) (u : Spectrum) (k : Frequency) :
    fourierT (trigSum s u) k = if k ∈ s then u k else 0 := by
  have h (i : Frequency) : Integrable
      (fun v => u i * (charT i v * conj (charT k v))) haarTorus :=
    (show Continuous _ by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [fourierT, trigSum_eval, sum_mul, mul_assoc]
  rw [integral_finset_sum _ (fun i _ => h i)]
  simp [integral_const_mul, charT_orthogonal]

def extension (f : Grid N → ℂ) : C(Torus,ℂ) :=
  trigSum (freqBox N) (fun k => dft f (index N k))

theorem extension_restrict (f : Grid N → ℂ) (x : Grid N) :
    extension f (gridPoint x) = f x := by
  rw [extension, trigSum_eval]
  simp only [charT_grid]
  exact (sum_index N (fun k => dft f k * mode k x)).symm.trans (dft_inversion f x)

theorem extension_coeff (f : Grid N → ℂ) (k : Frequency) :
    fourierT (extension f) k = if k ∈ freqBox N then dft f (index N k) else 0 :=
  fourierT_sum _ _ _

end Kawasaki
