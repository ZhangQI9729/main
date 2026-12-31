import Kawasaki.TestTopology

/-! Uniform smooth convergence of rescaled characters at arbitrary frequencies. -/
open MeasureTheory Filter Real UnitAddTorus
open scoped Topology ContDiff Real
noncomputable section
namespace Kawasaki.TorusDist
variable {u : Spectrum} {f : C(Torus,ℂ)} {k : Frequency} {m : ℕ}

def basis (k : Frequency) : Test := ⟨charT k,charT_smooth _⟩

theorem jet_scale (c : ℂ) (φ : Test) (m r : ℕ) :
    jets (scaleTest c φ) m r = c • jets φ m r := by
  ext x : 1
  exact iteratedFDeriv_const_smul_apply' (a := c)
    ((show ContDiff ℝ ∞ (fun z => φ.val (wrapT z)) from φ.property).of_le (order_le m)).contDiffAt

theorem jet_zero (m r : ℕ) : jets zeroTest m r = 0 := by
  have hz : scaleTest 0 zeroTest = zeroTest := Subtype.ext (zero_smul ℂ (0 : C(Torus,ℂ)))
  rw [← hz,jet_scale]
  exact zero_smul ℂ (jets zeroTest m r)

theorem jet_basis (m r : ℕ) (k : Frequency) :
    ‖jets (basis k) m r‖ ≤ (4*π*(1+freqLen k))^m := by
  have := freqLen_nonneg k
  exact (ContinuousMap.norm_le _ (by positivity)).mpr fun x => wave_derivatives k m x.val

def shrink (n : ℕ) (k : Frequency) : ℂ := ((n:ℂ)*(1+(freqLen k:ℂ))^n)⁻¹

theorem shrink_norm (n : ℕ) (k : Frequency) :
    ‖shrink n k‖ = ((n:ℝ)*(1+freqLen k)^n)⁻¹ := by
  have := freqLen_nonneg k
  rw [shrink,norm_inv,norm_mul,norm_pow,Complex.norm_natCast,← Complex.ofReal_one,
    ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem shrink_bound (m r n : ℕ) (k : Frequency) (hm : m ≤ n) (hn : 0 < n) :
    ‖jets (scaleTest (shrink n k) (basis (-k))) m r‖ ≤ (4*π)^m/(n:ℝ) := by
  have := freqLen_nonneg k
  rw [jet_scale]
  apply (norm_smul_le (shrink n k) (jets (basis (-k)) m r)).trans
  rw [shrink_norm]
  apply (mul_le_mul_of_nonneg_left (jet_basis m r (-k)) (by positivity)).trans
  rw [freqLen_neg,mul_pow,inv_mul_le_iff₀ (by positivity)]
  field_simp
  exact pow_le_pow_right₀ (by linarith) hm

theorem shrink_zero (k : ℕ → Frequency) :
    Tendsto (fun n => scaleTest (shrink n (k n)) (basis (-k n)))
      atTop (@nhds Test smoothTopology zeroTest) := by
  apply test_limit.mpr
  intro m r
  rw [jet_zero]
  refine (tendsto_zero_iff_norm_tendsto_zero (E := C(Ball r,Values m))).mpr ?_
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop m).and (eventually_gt_atTop 0) |>.mono fun n hn =>
      shrink_bound m r n (k n) hn.1 hn.2)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

end Kawasaki.TorusDist

