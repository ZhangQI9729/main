import Kawasaki.EnergyOUCoordinate

/-! A common measurable version of the scalar OU responses for every initial phase. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A M T D C K L t : ℝ}
  {ht : 0 ≤ T} {X Y : Trajectory T} {p q : Phase} {i : RealMode} {n : ℕ}
  {w v : Noise T} {φ : ℕ → ℕ}
  {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ m} {B : RealMode → ℝ → W → ℝ} {σ : ℝ} {G : ℝ → ℝ}

def scalarResponse (ht : 0 ≤ T) (ν A : ℝ) (i : RealMode) (x : Window T → ℝ) :=
  limUnder atTop (OU.convolution (fun t => x (DPath.point ht t)) (OU.damping ν A i) T)

theorem scalarResponse_meas (ht : 0 ≤ T) (ν A : ℝ) (i : RealMode) :
    Measurable (scalarResponse ht ν A i) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder (l := atTop) (f := fun n (x : Window T → ℝ) =>
    OU.convolution (fun t => x (DPath.point ht t)) (OU.damping ν A i) T n)
  intro n
  apply Measurable.stronglyMeasurable
  unfold OU.convolution JumpSystem.timeSum
  fun_prop

theorem Solves.ou_value (h : Solves ht ρ M D ν A 0 φ p w X) (i : RealMode) :
    scalarResponse ht ν A i (w i) =
      amplitudes (X ⟨T,ht,le_rfl⟩) i - OU.kernel (OU.damping ν A i) T 0 * amplitudes p i := by
  unfold scalarResponse
  apply Tendsto.limUnder_eq
  apply h.convolution
  intro l
  rw [show DPath.point ht l.val = l from Subtype.ext (clipTime_eq l.property)]

def ouShift (ν A T : ℝ) (p : Phase) (x : RealMode → ℝ) (i : RealMode) :=
  x i + OU.kernel (OU.damping ν A i) T 0 * amplitudes p i

theorem ouShift_meas (ν A T : ℝ) (p : Phase) : Measurable (ouShift ν A T p) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i).add measurable_const

theorem Evolution.ou_path (E : Evolution H M D ν A 0 σ T) :
    ∀ᵐ w ∂E.Q, ∀ p, amplitudes (E.finish p w) =
      ouShift ν A T p (fun i => scalarResponse E.G.ht ν A i (w i)) := by
  filter_upwards [E.all_starts] with w hw p
  funext i
  exact (sub_eq_iff_eq_add.mp (((hw p _).mpr rfl).1.ou_value i).symm)

end Kawasaki.Energy

