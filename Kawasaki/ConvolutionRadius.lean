import Kawasaki.ConvolutionTriplet

/-! Both real-radius approximations converge in the joint path norm to the same Wick triple. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {Z : Ω → C(Window T,Spectrum)} {m p n : ℕ}
open scoped ComplexConjugate

open Wick
variable {Y : Ω → Fin 3 → C(Window T,Little H (-s))}

def tripleAt (Z : Ω → C(Window T,Spectrum)) (H : Cutoff ρ) (s D : ℝ) (b : Bool) (R : ℝ)
    (w : Ω) (i : Fin 3) := pathPowerAt H (-s) D (i.val+1) b R (Z w)

omit [IsProbabilityMeasure P] in
theorem radial_lp {F : Ω → C(Window T,Little H (-s))} (h : PathWick P H s D m Z F)
    (b : Bool) {R : ℝ} (hR : 0 ≤ R) :
    AllLp P (fun w => pathPowerAt H (-s) D m b R (Z w)) := by
  let y : ℕ → ℝ := fun n => if n = ⌊R⌋₊ then R else n
  have hy : Chaos.unitRadii y := by
    intro n
    dsimp only [y]
    split
    · subst n
      exact ⟨Nat.floor_le hR,(Nat.lt_floor_add_one R).le⟩
    exact ⟨le_rfl,by linarith⟩
  simpa only [y,if_true] using (h.radial b y hy).1 ⌊R⌋₊

theorem Limits.real_radius (h : Limits P H s M D Z Y) (b : Bool) :
    (∀ R : ℝ, 0 ≤ R → AllLp P (tripleAt Z H s D b R)) ∧
    ∀ p : ℝ, 1 ≤ p → Tendsto
      (fun R : ℝ => ∫ w, ‖tripleAt Z H s D b R w - Y w‖^p ∂P) atTop (𝓝 0) := by
  have hm (i : Fin 3) (R : ℝ) : StronglyMeasurable
      (fun w => pathPowerAt H (-s) D (i.val+1) b R (Z w)) :=
    (pathPowerAt_cont H _ _ _ _ _).comp_stronglyMeasurable h.measurable
  constructor
  · intro R hR
    exact joint_lp (fun i => hm i R) (fun i => radial_lp (h.powers i) b hR)
  intro p hp
  apply Chaos.tendsto_of_unitRadii
  intro y hy
  exact joint_limit (fun i j => hm i (y j)) (fun i => (h.powers i).measurable)
    (fun i => ((h.powers i).radial b y hy).1) (fun i => (h.powers i).moments)
    (fun i => ((h.powers i).radial b y hy).2) p hp

end Kawasaki.Convolution

