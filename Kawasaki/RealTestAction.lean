import Kawasaki.ClassicalField
import Kawasaki.TestLaplacian

/-! Real-valued smooth tests and their action on real distributions. -/
open MeasureTheory Filter Real UnitAddTorus
open scoped Topology ContDiff Real
noncomputable section
namespace Kawasaki.TorusDist
variable {u : Spectrum} {f : C(Torus,ℂ)} {k : Frequency} {m : ℕ}
open scoped ComplexConjugate
variable {F : Torus → ℂ}

def conjugateTest (φ : Test) : Test :=
  ⟨⟨fun x => conj (φ.val x),Complex.continuous_conj.comp φ.val.continuous⟩,
    Complex.conjCLE.contDiff.comp φ.property⟩

def realPart (φ : Test) := scaleTest (2:ℂ)⁻¹ (plusTest φ (conjugateTest φ))

theorem realPart_apply (φ : Test) (x : Torus) : (realPart φ).val x = ((φ.val x).re:ℂ) := by
  change (2:ℂ)⁻¹*(φ.val x + conj (φ.val x)) = _
  rw [Complex.re_eq_add_conj,div_eq_inv_mul]

theorem realPart_eval (w : TorusDist) (hw : RealSpectrum w.modes) (φ : Test) :
    w.action (realPart φ) = ((w.action φ).re:ℂ) := by
  have he : w.action (conjugateTest φ) = conj (w.action φ) :=
    (real_iff w).mpr hw φ (conjugateTest φ) (fun _ => rfl)
  rw [realPart,action_smul,action_add,he,Complex.re_eq_add_conj,div_eq_inv_mul]

def polynomial (S : Finset Frequency) (z : Spectrum) := realPart (partialTest S z)

theorem polynomial_value (S : Finset Frequency) (z : Spectrum) (v : Torus) :
    (polynomial S z).val v = (realTest S z v : ℂ) := realPart_apply _ _

theorem polynomial_action (w : TorusDist) (hw : RealSpectrum w.modes)
    (S : Finset Frequency) (z : Spectrum) :
    w.action (polynomial S z) = (polyPair S z w.modes : ℂ) := by
  rw [polynomial,w.realPart_eval hw]
  exact congrArg Complex.ofReal (w.test_value S z)

end Kawasaki.TorusDist

