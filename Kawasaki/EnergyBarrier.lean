import Kawasaki.EnergyHeatCausal

/-! The first hitting time of the sharp Wick norm, with no-hit value T+1 on a finite horizon. -/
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


def wickGauge (W : Fin 3 → Paths H T) (l : Window T) := ‖fun j => W j l‖

theorem wickGauge_cont (H : Cutoff ρ) (T : ℝ) :
    Continuous (fun p : (Fin 3 → Paths H T) × Window T => wickGauge p.1 p.2) :=
  (continuous_pi fun j => ((continuous_apply j).comp continuous_fst).eval continuous_snd).norm

theorem wickGauge_le (W : Fin 3 → Paths H T) (l : Window T) : wickGauge W l ≤ ‖W‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg W)).mpr fun j =>
    ((W j).norm_coe_le_norm l).trans (norm_le_pi_norm W j)

def beforeExit (r₀ : ℝ) (W : Fin 3 → Paths H T) (l : Window T) :=
  ∀ s ≤ l, wickGauge W s < 3*r₀

theorem beforeExit.earlier (hw : beforeExit r₀ W l) (hh : h ≤ l) :
    beforeExit r₀ W h := fun s hs => hw s (hs.trans hh)

theorem beforeExit.bound (hw : beforeExit r₀ W l) (j : Fin 3) (s : Window T) (hs : s ≤ l) :
    ‖W j s‖ ≤ 3*r₀ :=
  (norm_le_pi_norm (fun i => W i s) j).trans (hw s hs).le

theorem sharp_no_exit (hr : 0 < r₀) (hw : ‖W‖ ≤ 2*r₀) (l : Window T) :
    beforeExit r₀ W l := fun s _ => (wickGauge_le W s).trans_lt (hw.trans_lt (by linarith))

theorem hit_compact (r₀ : ℝ) (W : Fin 3 → Paths H T) :
    IsCompact {s | 3*r₀ ≤ wickGauge W s} := by
  have hc : Continuous (wickGauge W) :=
    (continuous_pi (fun j => (W j).continuous)).norm
  exact (isClosed_le continuous_const hc).isCompact

open Classical in
def exitTime (r₀ : ℝ) (W : Fin 3 → Paths H T) : ℝ :=
  if h : {s | 3*r₀ ≤ wickGauge W s}.Nonempty then
    ((hit_compact r₀ W).exists_isLeast h).choose.val else T+1

theorem beforeExit_iff (r₀ : ℝ) (W : Fin 3 → Paths H T) (l : Window T) :
    beforeExit r₀ W l ↔ l.val < exitTime r₀ W := by
  unfold exitTime
  split
  next h =>
    obtain ⟨ha,hb⟩ := ((hit_compact r₀ W).exists_isLeast h).choose_spec
    constructor
    · intro hw
      exact lt_of_not_ge fun he => (hw _ he).not_ge ha
    intro he s hs
    exact lt_of_not_ge fun hh => he.not_ge ((hb hh).trans hs)
  next h =>
    exact iff_of_true (fun s _ => lt_of_not_ge fun hh => h ⟨s,hh⟩)
      (l.property.2.trans_lt (lt_add_one T))

end Kawasaki.Energy

