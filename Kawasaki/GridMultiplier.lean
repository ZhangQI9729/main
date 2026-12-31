import Kawasaki.KernelL1

/-! Real symbols acting on complex grid functions. The extension kernel
is normalized for counting measure, hence includes the factor ε². -/
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki
variable {N : ℕ}

def gridOp (a : Frequency → ℝ) (f : Grid N → ℂ) (x : Grid N) :=
  ∑ k : Grid N, a (centered k) * dft f k * mode k x

def evalKernel (N : ℕ) (a : Frequency → ℝ) (v : Torus) : ℂ :=
  ((mesh N:ℂ)^2) * trigSum (freqBox N) (fun k => a k) v

def stencil (N : ℕ) (a : Frequency → ℝ) (z : Grid N) := evalKernel N a (gridPoint z)

theorem gridOp_dft (a : Frequency → ℝ) (f : Grid N → ℂ) (k : Grid N) :
    dft (gridOp a f) k = a (centered k) * dft f k := by
  simp only [dft, rawFT, gridOp, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, mode_orthogonal]
  simp only [mul_ite, mul_zero, sum_ite_eq',mem_univ,if_true]
  have hc : (Fintype.card (Grid N) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem gridOp_ext_coeff (a : Frequency → ℝ) (f : Grid N → ℂ) (k : Frequency) :
    fourierT (extension (gridOp a f)) k = a k * fourierT (extension f) k := by
  rw [extension_coeff,extension_coeff]
  split
  · rename_i hk
    rw [gridOp_dft,centered_index (mem_freqBox.mp hk)]
  rw [mul_zero]

theorem gridOp_extension (a : Frequency → ℝ) (f : Grid N → ℂ) :
    extension (gridOp a f) = trigSum (freqBox N) (fun k => a k * dft f (index N k)) := by
  ext v
  unfold extension
  rw [trigSum_eval,trigSum_eval]
  exact sum_congr rfl fun k hk => by rw [gridOp_dft,centered_index (mem_freqBox.mp hk)]

theorem gridOp_one (f : Grid N → ℂ) : gridOp (fun _ => 1) f = f := by
  funext x
  simpa only [gridOp,Complex.ofReal_one,one_mul] using dft_inversion f x

theorem gridOp_sub (a b : Frequency → ℝ) (f : Grid N → ℂ) :
    gridOp (a-b) f = gridOp a f - gridOp b f := by
  funext x
  simp only [gridOp, Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

theorem gridOp_comp (a b : Frequency → ℝ) (f : Grid N → ℂ) :
    gridOp a (gridOp b f) = gridOp (a*b) f := by
  funext x
  simp only [gridOp,Pi.mul_apply,Complex.ofReal_mul, mul_assoc]
  exact sum_congr rfl fun k _ => by rw [gridOp_dft,mul_assoc]

theorem gridOp_eval (a : Frequency → ℝ) (f : Grid N → ℂ) (v : Torus) :
    extension (gridOp a f) v = ∑ y, evalKernel N a (v-gridPoint y)*f y := by
  have hc : (Fintype.card (Grid N) : ℂ) = ((mesh N:ℂ)^2)⁻¹ := by
    exact_mod_cast congrArg Complex.ofReal (mesh_card N)
  rw [gridOp_extension, trigSum_eval]
  simp only [dft,rawFT,hc,div_inv_eq_mul,evalKernel,trigSum_eval,charT_sub,
    charT_grid,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun y _ => by ring

theorem gridOp_conv (a : Frequency → ℝ) (f : Grid N → ℂ) :
    gridOp a f = convGrid (stencil N a) f := by
  funext x
  simpa only [extension_restrict, convGrid,stencil,gridPoint_sub] using
    gridOp_eval a f (gridPoint x)

theorem stencil_sum (N : ℕ) (a : Frequency → ℝ) : ∑ z, stencil N a z = a 0 := by
  let f : Grid N → ℂ := mode 0
  have he : gridOp a f 0 = a 0 := by
    have hz : centered (0 : Grid N) = 0 := by simp [centered]
    simp [gridOp, f, dft_mode,hz]
  rw [gridOp_conv] at he
  rw [← Equiv.sum_comp (Equiv.subLeft (0 : Grid N)) (stencil N a)]
  simpa only [convGrid, f, mode_zero_left, mul_one] using he

theorem evalKernel_sub (N : ℕ) (a b : Frequency → ℝ) (v : Torus) :
    evalKernel N (a-b) v = evalKernel N a v - evalKernel N b v := by
  simp only [evalKernel,trigSum_eval,Pi.sub_apply,Complex.ofReal_sub,sub_mul,
    sum_sub_distrib,mul_sub]

theorem stencil_sub (N : ℕ) (a b : Frequency → ℝ) (z : Grid N) :
    stencil N (a-b) z = stencil N a z - stencil N b z := evalKernel_sub _ _ _ _

theorem stencil_one (N : ℕ) (z : Grid N) :
    stencil N (fun _ => 1) z = if z = 0 then 1 else 0 := by
  let f : Grid N → ℂ := fun x => if x = 0 then 1 else 0
  have he := congrFun (gridOp_conv (fun _ => 1) f) z
  rw [gridOp_one] at he
  simpa [convGrid,f] using he.symm

end Kawasaki
