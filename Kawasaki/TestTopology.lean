import Kawasaki.TestDerivatives
import Mathlib.Analysis.Calculus.SmoothSeries

/-! The smooth test topology is uniform convergence of all derivatives of periodic lifts
on compact sets. Integer closed balls exhaust the plane. -/
open MeasureTheory Filter Real UnitAddTorus
open scoped Topology ContDiff Real
noncomputable section
namespace Kawasaki.TorusDist
variable {u : Spectrum} {f : C(Torus,ℂ)} {k : Frequency} {m : ℕ}

theorem order_le (m : ℕ) : (m:WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (le_top : (m:ℕ∞) ≤ ⊤)

abbrev Ball (r : ℕ) := ↥(Metric.closedBall (0:Plane) r)
abbrev Values (m : ℕ) := Plane [×m]→L[ℝ] ℂ

def jets (φ : Test) (m r : ℕ) : C(Ball r,Values m) :=
  ⟨fun x => iteratedFDeriv ℝ m (fun z => φ.val (wrapT z)) x.val,
    ((show ContDiff ℝ ∞ (fun z => φ.val (wrapT z)) from φ.property).continuous_iteratedFDeriv
      (order_le _)).comp continuous_subtype_val⟩

def smoothTopology : TopologicalSpace Test := TopologicalSpace.induced jets inferInstance

def TestContinuous (L : Test → ℂ) := @Continuous _ _ smoothTopology _ L

theorem test_limit {I : Type*} {l : Filter I} {X : I → Test} {φ : Test} :
    Tendsto X l (@nhds Test smoothTopology φ) ↔
    ∀ m r, Tendsto (fun i => jets (X i) m r) l (𝓝 (jets φ m r)) := by
  rw [smoothTopology,nhds_induced,tendsto_comap_iff,tendsto_pi_nhds]
  exact forall_congr' fun m => tendsto_pi_nhds

def zeroTest : Test := ⟨0,contDiff_const⟩

def scaleTest (c : ℂ) (φ : Test) : Test :=
  ⟨c • φ.val,ContDiff.const_smul c φ.property⟩

def plusTest (φ ψ : Test) : Test :=
  ⟨φ.val+ψ.val,ContDiff.add φ.property ψ.property⟩

structure IsDistribution (L : Test → ℂ) : Prop where
  add : ∀ φ ψ, L (plusTest φ ψ) = L φ + L ψ
  smul : ∀ c φ, L (scaleTest c φ) = c * L φ
  continuous : TestContinuous L

end Kawasaki.TorusDist

