import Kawasaki.DistributionOrder

/-! Exact correspondence between polynomially growing spectra and the smooth dual. -/
open MeasureTheory Filter Real UnitAddTorus
open scoped Topology ContDiff Real
noncomputable section
namespace Kawasaki.TorusDist
variable {u : Spectrum} {f : C(Torus,ℂ)} {k : Frequency} {m : ℕ}

theorem jet_add (φ ψ : Test) (m r : ℕ) :
    jets (plusTest φ ψ) m r = jets φ m r + jets ψ m r := by
  ext x : 1
  exact iteratedFDeriv_add_apply'
    ((show ContDiff ℝ ∞ (fun z => φ.val (wrapT z)) from φ.property).of_le (order_le m)).contDiffAt
    ((show ContDiff ℝ ∞ (fun z => ψ.val (wrapT z)) from ψ.property).of_le (order_le m)).contDiffAt

def subtract (φ ψ : Test) := plusTest φ (scaleTest (-1) ψ)

theorem seminorm_zero {I : Type*} {l : Filter I} {X : I → Test} {φ : Test}
    (h : Tendsto X l (@nhds Test smoothTopology φ)) (m : ℕ) :
    Tendsto (fun i => seminorm (subtract (X i) φ) m) l (𝓝 0) := by
  have hz (j r : ℕ) : Tendsto (fun i => ‖jets (subtract (X i) φ) j r‖) l (𝓝 0) := by
    simp only [subtract,jet_add,jet_scale,neg_one_smul ℂ (jets φ j r),← sub_eq_add_neg]
    exact (tendsto_iff_norm_sub_tendsto_zero (E := C(Ball r,Values j))).mp (test_limit.mp h j r)
  simpa only [mul_zero,zero_mul,add_zero] using
    (hz 0 1).add (((hz m (m+1)).const_mul (‖Complex.reCLM‖ + ‖Complex.imCLM‖)).mul_const (2^m))

theorem distribution (w : TorusDist) : IsDistribution w.action := by
  letI : TopologicalSpace Test := smoothTopology
  refine ⟨w.action_add,w.action_smul,continuous_iff_continuousAt.mpr fun φ => ?_⟩
  obtain ⟨n,h⟩ := w.growth
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht := ((seminorm_zero (tendsto_id (x := 𝓝 φ)) (n+3)).const_mul (n:ℝ)).mul_const
    (∑' k : Frequency, 1/(1+freqLen k)^3)
  rw [mul_zero,zero_mul] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun ψ => ?_) ht
  have he := w.action_bound h (subtract ψ φ)
  simpa only [subtract,action_add,action_smul,neg_one_mul,← sub_eq_add_neg] using he

theorem classical_iff (L : Test → ℂ) :
    IsDistribution L ↔ ∃! w : TorusDist, w.action = L :=
  ⟨fun h => h.represents,by rintro ⟨w,rfl,_⟩; exact w.distribution⟩

end Kawasaki.TorusDist

