import Kawasaki.EnergyItoZero

/-! The integrated predictable signal in projected coordinates. -/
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


theorem integratedSignal_disk (ht : 0 ≤ T) (hb : MemLp b 2 (timeLaw T))
    (n : ℕ) (l : Window T) :
    bandSignal n (integratedSignal ht b) l = diskPhase n (∫ t, b t ∂timeLaw l) := by
  have hi := (hb.mono_measure (time_le l.property.2)).integrable (by norm_num)
  apply amplitudes_inj
  funext i
  by_cases hk : i ∈ cut n
  · rw [bandSignal_mode hk,disk_amp hk,integratedSignal_eval ht hb]
    exact (√(rate i) • readCoord i).integral_comp_comm hi
  rw [amplitudes,amplitudes,bandSignal_band n _ _ i hk,diskPhase_band n _ i hk]

theorem integratedSignal_bound (ht : 0 ≤ T) (hb : MemLp b 2 (timeLaw T))
    (hK : 0 ≤ K) (g : ∀ t, ‖b t‖ ≤ K) (n : ℕ) :
    ‖bandSignal n (integratedSignal ht b)‖ ≤ T*K := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro l
  have hi := (hb.mono_measure (time_le l.property.2)).integrable (by norm_num)
  rw [integratedSignal_disk ht hb]
  refine (diskPhase_norm _ _).trans ((norm_integral_le_integral_norm _).trans ?_)
  refine (integral_mono hi.norm (integrable_const K) g).trans ?_
  rw [time_const l.property.1]
  exact mul_le_mul_of_nonneg_right l.property.2 hK

end Kawasaki.Energy

