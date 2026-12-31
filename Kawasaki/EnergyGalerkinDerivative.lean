import Kawasaki.EnergyBandEquivalence

/-! Directional differentiability of the actual projected solution, including variations of the driving path. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}

theorem diskRun_response (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (hc : 0 < χ) (D M A : ℝ) (p : Phase) (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0) :
    diskRun ht ρ D M ν A χ n p w =
      response ht (drift_smooth H hn D M ν A χ) (bandInput n p w) :=
  ((residual_galerkin ht H hn hw).mp (response_solves ht H hn hν hc D M A _)).run_eq H hn hν hc

theorem diskRun_solves (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (hc : 0 < χ) (D M A : ℝ) (p : Phase) (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0) :
    Galerkin ht ρ D M ν A χ n p w (diskRun ht ρ D M ν A χ n p w) := by
  rw [diskRun_response ht H hn hν hc _ _ _ p hw]
  exact (residual_galerkin ht H hn hw).mp (response_solves ht H hn hν hc D M A _)

def initialDerivative (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (D M ν A χ : ℝ)
    (p q : Phase) (w : Noise T) :=
  firstVariation ht (drift_smooth H hn D M ν A χ)
    (diskRun ht ρ D M ν A χ n p w) (diskPhase n q)

theorem diskRun_initial (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (hc : 0 < χ) (D M A : ℝ) (p q : Phase) (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0) :
    HasDerivAt (fun u : ℝ => diskRun ht ρ D M ν A χ n (p+u • q) w)
      (initialDerivative ht H hn D M ν A χ p q w) 0 := by
  have he := (residual_galerkin ht H hn hw).mpr (diskRun_solves ht H hn hν hc D M A p hw)
  have hd := response_direction ht (drift_smooth H hn D M ν A χ)
    (diskRun ht ρ D M ν A χ n p w) (ContinuousMap.const (Window T) (diskPhase n q))
  rw [he] at hd
  have hf (u : ℝ) := diskRun_response ht H hn hν hc D M A (p+u • q) hw
  simp_rw [hf,bandInput_perturb]
  exact hd

theorem initialDerivative_band (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (hc : 0 < χ) (D M A : ℝ) (p q : Phase) (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0) (s : Window T) :
    InBand n (initialDerivative ht H hn D M ν A χ p q w s) := by
  intro i hi
  let L : Trajectory T →L[ℝ] ℝ := (readCoord i).comp (ContinuousMap.evalCLM ℝ s)
  have hh := L.hasFDerivAt.comp_hasDerivAt 0 (diskRun_initial ht H hn hν hc D M A p q hw)
  have hf : (L ∘ fun u : ℝ => diskRun ht ρ D M ν A χ n (p+u • q) w) = fun _ => 0 :=
    funext fun u => (diskRun_solves ht H hn hν hc D M A _ hw).band s i hi
  exact hh.unique (hf.symm ▸ hasDerivAt_const (0:ℝ) (0:ℝ))

end Kawasaki.Energy

