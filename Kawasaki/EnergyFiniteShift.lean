import Kawasaki.EnergyProjectedHeat

/-! The Galerkin solution and its shifted equation for arbitrary retained OU inputs. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}
variable {k : Frequency} {j m : ℕ} {U : Spectrum}
open Wick
variable {γ : ℝ} {u : ℝ} {R : ProductRule (1/2) roughOrder C}
variable {r₀ : ℝ} {S : Set ℝ}
variable {z : Phase} {v : Noise T} {l : Window T}


theorem Galerkin.shift_of_modes (h : Galerkin ht ρ D M ν A χ n p w X) (H : Cutoff ρ) (hn : 0 < n)
    (hz : ∀ i ∈ cut n, ∀ s : Window T, weakNoise ht ν 0 0 i s (diskPath n Z) 0 = w i s) :
    ProjectedShift ht ρ D M ν A χ n p Z (X - diskPath n Z) := by
  refine ⟨fun t => (h.band t).sub (diskPhase_band n (Z t)),?_,fun i hi =>
    ⟨time_int (galSpeed_cont _ H hn _ _ _ _ _ _ _ _) T,fun t hs => ?_⟩⟩
  · rw [ContinuousMap.sub_apply,h.start]
  let s : Window T := ⟨t,hs⟩
  have he := h.equation i hi s
  have hw := weakNoise_split ht ν A 0 i s (X - diskPath n Z) (diskPath n Z) 0
  rw [sub_add_cancel,hz i hi] at hw
  unfold weakNoise at hw he
  rw [unfold_at ht _ hs,unfold_at ht _ (left_mem_Icc.mpr ht)]
  have hi' := galSpeed_int ht H hn D M ν A χ (X-diskPath n Z) (diskPath n Z) i s
  rw [sub_add_cancel] at hi'
  dsimp [s] at he hw hi'
  rw [hi']
  linear_combination he - hw

theorem projectedHeat_disk (ht : 0 ≤ T) (ν : ℝ) (n : ℕ) (z : Phase) (w : Noise T) :
    diskPath n (projectedHeat ht ν n z w) = projectedHeat ht ν n z w :=
  ContinuousMap.ext fun t => (projectedHeat_band ht ν n z w t).disk_eq

theorem shifted_diskRun (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (hc : 0 < χ) (D M A : ℝ) (z p : Phase) (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0) :
    let Z := projectedHeat ht ν n z w
    ProjectedShift ht ρ D M ν A χ n p Z (diskRun ht ρ D M ν A χ n p w - diskPath n Z) := by
  apply (diskRun_solves ht H hn hν hc D M A p hw).shift_of_modes H hn
  intro i hi s
  rw [projectedHeat_disk]
  exact projectedHeat_weak ht ν z hw hi s

theorem finiteDerivative_bound (H : Cutoff ρ) (hd : Dual ρ C) (hn : 0 < n)
    (hν : 0 < ν) (hc : 0 < χ) (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0)
    (s : Window T) (hu : ∀ j t, t ≤ s → ‖sharpPowers H D n (projectedHeat ht ν n z w) j t‖ ≤ B)
    (hp : ‖p‖ ≤ L) (q : Phase) :
    ‖initialDerivative ht H hn D M ν A χ p q w s‖ ≤
      localizedCost C ν A χ M T (L+1) B * ‖q‖ :=
  initialDerivative_estimate H hd hn hν hc hw
    (fun p => shifted_diskRun ht H hn hν hc D M A z p hw) s hu hp q

end Kawasaki.Energy

