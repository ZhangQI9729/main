import Kawasaki.EnergyItoTraces

/-! The projected heat process uses only the noise up to the evaluation time. -/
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
variable {b : ℝ → Phase}
variable {Q : Measure (Noise T)} {σ : ℝ}
variable {W : Fin 3 → Paths H T} {h : Window T} {J : Noise T → Trajectory T}


theorem Galerkin.prefix_unique (hx : Galerkin ht ρ D M ν A χ n p w X)
    (hy : Galerkin ht ρ D M ν A χ n p v Y) (H : Cutoff ρ) (hn : 0 < n)
    (hν : 0 < ν) (hc : 0 ≤ χ) (hs : SameBefore l w v) :
    X l = Y l := by
  have he : (fun i => shorten l.property.2 (w i)) = (fun i => shorten l.property.2 (v i)) :=
    funext fun i => ContinuousMap.ext fun s => hs i (includeTime l.property.2 s) s.property.2
  have ha := hx.shorten_to l
  rw [he] at ha
  have hu := ha.controlled_growth (hy.shorten_to l) H hn hν hc MemLp.zero (Adds.zero _)
    ⟨l,l.property.1,le_rfl⟩
  rw [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),action_zero,add_zero,mul_zero] at hu
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_sq_le_sq (hu.trans (sq_nonneg 0)) le_rfl) (norm_nonneg _)))

theorem projectedHeat_galerkin (ht : 0 ≤ T) (ν : ℝ) (n : ℕ) (z : Phase)
    (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0) :
    Galerkin ht ρ 0 0 ν 0 0 n z w (projectedHeat ht ν n z w) := by
  refine ⟨projectedHeat_band _ _ _ _ _,projectedHeat_initial _ _ _ _ hw,fun i hi s => ?_⟩
  rw [projectedHeat_weak _ _ _ hw hi,zero_mul,zero_mul,add_zero]

theorem projectedHeat_causal (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (z : Phase) (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0) (hs : SameBefore l w v) :
    projectedHeat ht ν n z w l = projectedHeat ht ν n z v l := by
  have hv (i) : v i ⟨0,le_rfl,ht⟩ = 0 :=
    (hs i ⟨0,le_rfl,ht⟩ l.property.1).symm.trans (hw i)
  exact (projectedHeat_galerkin ht ν n z hw).prefix_unique
    (projectedHeat_galerkin ht ν n z hv) H hn hν le_rfl hs

end Kawasaki.Energy

