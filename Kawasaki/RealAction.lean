import Kawasaki.RegularDistribution

/-! Correspondence with real distributions and evaluation at the constant test. -/
open MeasureTheory Filter Real UnitAddTorus
open scoped Topology ContDiff Real
noncomputable section
namespace Kawasaki.TorusDist
variable {u : Spectrum} {f : C(Torus,ℂ)} {k : Frequency} {m : ℕ}
open scoped ComplexConjugate
variable {F : Torus → ℂ}

def ClassicalDual.real (L : ClassicalDual) :=
  ∀ φ ψ : Test, (∀ x, ψ.val x = conj (φ.val x)) → L.eval ψ = conj (L.eval φ)

theorem real_iff (w : TorusDist) :
    (classical w).real ↔ RealSpectrum w.modes := by
  constructor
  · intro h k
    have he := h (basis (-k)) (basis (- -k)) (fun x => charT_neg _ x)
    exact (w.mode (-k)).symm.trans (he.trans (congrArg conj (w.mode k)))
  intro hw φ ψ h
  have hh (k : Frequency) : fourierT ψ.val (-k) = conj (fourierT φ.val k) := by
    simp only [fourierT,h,← integral_conj,charT_neg,map_mul,starRingEnd_self_apply]
  change (∑' k, w.modes (-k) * fourierT ψ.val k) =
    conj (∑' k, w.modes (-k) * fourierT φ.val k)
  rw [Complex.conj_tsum,← (Equiv.neg Frequency).tsum_eq]
  apply tsum_congr
  intro k
  change w.modes (- -k) * fourierT ψ.val (-k) = _
  rw [hh,hw (-k),map_mul]

theorem eval_one (w : TorusDist) : (classical w).eval (basis 0) = w.modes 0 := by
  simpa only [neg_zero] using w.mode 0

theorem basis_zero (x : Torus) : (basis 0).val x = 1 := by simp [basis]

theorem grid_real {N : ℕ} (K : Kac (Grid N)) (d b : ℝ) (σ : Config (Grid N)) :
    (classicalGrid K d b σ).real := by
  apply (real_iff (grid K d b σ)).mpr
  rw [modes_grid]
  exact extension_real _

end Kawasaki.TorusDist

