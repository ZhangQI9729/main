import Kawasaki.TestGrowth

/-! Termwise differentiation of smooth Fourier expansions to all orders. -/
open MeasureTheory Filter Real UnitAddTorus
open scoped Topology ContDiff Real
noncomputable section
namespace Kawasaki.TorusDist
variable {u : Spectrum} {f : C(Torus,ℂ)} {k : Frequency} {m : ℕ}

def cost (φ : Test) (m : ℕ) (k : Frequency) :=
  ‖fourierT φ.val k‖ * (4*π*(1+freqLen k))^m

theorem cost_sum (φ : Test) (m : ℕ) : Summable (cost φ m) := by
  apply ((φ.property.rapid.weighted m).mul_left ((4*π)^m)).congr
  intro k
  dsimp only [cost]
  rw [Real.rpow_natCast,mul_pow (4*π)]
  ring

def term (φ : Test) (k : Frequency) := fourierT φ.val k • wave k

theorem term_smooth (φ : Test) (k : Frequency) : ContDiff ℝ ∞ (term φ k) :=
  ContDiff.const_smul (fourierT φ.val k) (show ContDiff ℝ ∞ (wave k) from charT_smooth k)

theorem term_bound (φ : Test) (m : ℕ) (k : Frequency) (x : Plane) :
    ‖iteratedFDeriv ℝ m (term φ k) x‖ ≤ cost φ m k := by
  have he : ContDiff ℝ ∞ (wave k) := charT_smooth k
  rw [term,iteratedFDeriv_const_smul_apply ((he.of_le (order_le m)).contDiffAt)]
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
    (wave_derivatives k m x) (norm_nonneg _))

theorem sum_term (φ : Test) (x : Plane) : (∑' k, term φ k x) = φ.val (wrapT x) := by
  exact ((ContinuousMap.evalCLM ℂ (wrapT x)).hasSum
    (fourierT_inversion _ φ.property.rapid.summable)).tsum_eq

theorem derivative_series (φ : Test) (m : ℕ) (x : Plane) :
    iteratedFDeriv ℝ m (fun y => φ.val (wrapT y)) x =
      ∑' k, iteratedFDeriv ℝ m (term φ k) x := by
  simp_rw [← sum_term φ]
  exact iteratedFDeriv_tsum_apply (N := ⊤) (term_smooth φ) (fun i _ => cost_sum φ i)
    (fun i k x _ => term_bound φ i k x) le_top x

set_option maxHeartbeats 600000 in
theorem jet_series (φ : Test) (m r : ℕ) :
    HasSum (fun k => jets (scaleTest (fourierT φ.val k) (basis k)) m r) (jets φ m r) := by
  have hh : Summable (fun k => jets (scaleTest (fourierT φ.val k) (basis k)) m r) := by
    refine Summable.of_norm_bounded (E := C(Ball r,Values m)) (cost_sum φ m) fun k => ?_
    rw [jet_scale]
    exact (norm_smul_le (fourierT φ.val k) (jets (basis k) m r)).trans
      (mul_le_mul_of_nonneg_left (jet_basis m r k) (norm_nonneg _))
  apply hh.hasSum_iff.mpr
  ext x : 1
  exact ((ContinuousMap.evalCLM ℝ x).map_tsum hh).trans (derivative_series φ m x.val).symm

end Kawasaki.TorusDist

