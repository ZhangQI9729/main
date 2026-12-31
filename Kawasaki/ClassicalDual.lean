import Kawasaki.DistributionContinuity

/-! Topological identification with the dual of smooth tests equipped with pointwise convergence. -/
open MeasureTheory Filter Real UnitAddTorus
open scoped Topology ContDiff Real
noncomputable section
namespace Kawasaki.TorusDist
variable {u : Spectrum} {f : C(Torus,ℂ)} {k : Frequency} {m : ℕ}

structure ClassicalDual where
  eval : Test → ℂ
  linear_continuous : IsDistribution eval

namespace ClassicalDual
instance : TopologicalSpace ClassicalDual := TopologicalSpace.induced eval inferInstance
instance : MeasurableSpace ClassicalDual := borel ClassicalDual
instance : BorelSpace ClassicalDual := ⟨rfl⟩

theorem eval_injective : Function.Injective eval := by
  rintro ⟨L,h⟩ ⟨L',h'⟩ he
  change L = L' at he
  subst L'
  rfl

def expand (L : ClassicalDual) : TorusDist :=
  ⟨fun k => L.eval (basis (-k)),L.linear_continuous.growth⟩

theorem expand_eval (L : ClassicalDual) : L.expand.action = L.eval := by
  obtain ⟨w,he,_⟩ := L.linear_continuous.represents
  have hw : L.expand = w := by
    apply modes_inj
    funext k
    change L.eval (basis (-k)) = _
    rw [← he]
    exact mode w k
  rw [hw,he]

theorem expand_cont : Continuous expand := by
  apply (show Topology.IsInducing action from ⟨rfl⟩).continuous_iff.mpr
  simpa only [Function.comp_def,expand_eval] using continuous_induced_dom (f := eval)

end ClassicalDual

def classical : TorusDist ≃ₜ ClassicalDual where
  toFun u := ⟨u.action,u.distribution⟩
  invFun := ClassicalDual.expand
  left_inv w := modes_inj (funext fun k => mode w k)
  right_inv L := ClassicalDual.eval_injective L.expand_eval
  continuous_toFun := (show Topology.IsInducing ClassicalDual.eval from ⟨rfl⟩).continuous_iff.mpr
    (continuous_induced_dom (f := action))
  continuous_invFun := ClassicalDual.expand_cont

def asClassical (p : ProbabilityMeasure TorusDist) : ProbabilityMeasure ClassicalDual :=
  p.map classical.continuous.measurable.aemeasurable

def asFourier (p : ProbabilityMeasure ClassicalDual) : ProbabilityMeasure TorusDist :=
  p.map classical.symm.continuous.measurable.aemeasurable

theorem classical_inverse (p : ProbabilityMeasure ClassicalDual) : asClassical (asFourier p) = p := by
  apply ProbabilityMeasure.toMeasure_injective
  change (p.toMeasure.map classical.symm).map classical = p.toMeasure
  rw [Measure.map_map classical.continuous.measurable classical.symm.continuous.measurable]
  simp

theorem fourier_inverse (p : ProbabilityMeasure TorusDist) : asFourier (asClassical p) = p := by
  apply ProbabilityMeasure.toMeasure_injective
  change (p.toMeasure.map classical).map classical.symm = p.toMeasure
  rw [Measure.map_map classical.symm.continuous.measurable classical.continuous.measurable]
  simp

end Kawasaki.TorusDist

