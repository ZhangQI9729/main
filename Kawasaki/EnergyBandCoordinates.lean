import Kawasaki.EnergyGalerkinEstimates

/-! Real finite-dimensional coordinates for the projected differential equation. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}
variable {k : Frequency} {V : ℝ}

abbrev Modes (n : ℕ) := ↥(cut n) → ℝ

def analyze (n : ℕ) (p : Phase) : Modes n := fun i => p i.val
def synthesize (n : ℕ) (x : Modes n) : Phase := ∑ i : ↥(cut n), axis i.val (x i)

theorem analyze_cont (n : ℕ) : Continuous (analyze n) :=
  continuous_pi fun i => phase_eval i.val

theorem synthesize_cont (n : ℕ) : Continuous (synthesize n) :=
  continuous_finset_sum _ fun i _ => (axis_cont i.val).comp (continuous_apply i)

theorem analyze_norm (n : ℕ) (p : Phase) : ‖analyze n p‖ ≤ ‖p‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    lp.norm_apply_le_norm (by norm_num) p i.val

theorem synthesize_keep (x : Modes n) (hi : i ∈ cut n) :
    synthesize n x i = x ⟨i,hi⟩ := by
  simp only [synthesize,lp.coeFn_sum,Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem (⟨i,hi⟩ : ↥(cut n)) (Finset.mem_univ _),axis_same]
  exact fun j _ hj => axis_other (fun he => hj (Subtype.ext he.symm)) _

theorem synthesize_band (x : Modes n) : InBand n (synthesize n x) := by
  intro i hi
  simp only [synthesize,lp.coeFn_sum,Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => axis_other (fun (h : i = j.val) => hi (h.symm ▸ j.property)) _

theorem analyze_synthesize (n : ℕ) (x : Modes n) : analyze n (synthesize n x) = x :=
  funext fun i => synthesize_keep x i.property

theorem synthesize_analyze (n : ℕ) (p : Phase) : synthesize n (analyze n p) = diskPhase n p :=
  Finset.sum_attach (cut n) (fun i => axis i (p i))

theorem synthesize_coord (n : ℕ) (i : RealMode) :
    ContDiff ℝ 1 (fun x => synthesize n x i) := by
  by_cases hi : i ∈ cut n
  · simp_rw [fun x : Modes n => synthesize_keep x hi]
    fun_prop
  simp_rw [fun x : Modes n => synthesize_band x i hi]
  exact contDiff_const

end Kawasaki.Energy

