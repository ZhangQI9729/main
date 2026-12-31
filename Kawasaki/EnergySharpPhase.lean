import Kawasaki.EnergyEnhancedDifference

/-! Sharp orthogonal projections in the homogeneous negative Sobolev norm. -/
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

def InBand (n : ℕ) (p : Phase) := ∀ i ∉ cut n, p i = 0

def diskPhase (n : ℕ) (p : Phase) : Phase := ∑ i ∈ cut n, axis i (p i)

theorem diskPhase_cont (n : ℕ) : Continuous (diskPhase n) :=
  continuous_finset_sum _ fun i _ => (axis_cont i).comp (phase_eval i)

theorem diskPhase_limit (p : Phase) : Tendsto (fun n => diskPhase n p) atTop (𝓝 p) :=
  (phase_sum p).comp cut_cofinal

theorem diskPhase_band (n : ℕ) (p : Phase) : InBand n (diskPhase n p) := by
  intro j hj
  simp only [diskPhase,lp.coeFn_sum,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => axis_other (fun (he : j = i) => hj (he.symm ▸ hi)) _

theorem diskPhase_keep (hi : i ∈ cut n) (p : Phase) : diskPhase n p i = p i := by
  simp only [diskPhase,lp.coeFn_sum,Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => axis_other (Ne.symm hj) _),axis_same]

theorem InBand.disk_eq (h : InBand n p) : diskPhase n p = p := by
  apply lp.ext
  funext i
  by_cases hi : i ∈ cut n
  · exact diskPhase_keep hi p
  exact ((diskPhase_band n p) i hi).trans (h i hi).symm

theorem InBand.mono (h : InBand n p) (hl : n ≤ m) : InBand m p :=
  fun i hi => h i (fun e => hi (cut_subset hl e))

theorem InBand.sub (hp : InBand n p) (hq : InBand n q) : InBand n (p-q) := by
  intro i hi
  rw [lp.coeFn_sub,Pi.sub_apply,hp i hi,hq i hi,sub_zero]

theorem InBand.add (hp : InBand n p) (hq : InBand n q) : InBand n (p+q) := by
  intro i hi
  rw [lp.coeFn_add,Pi.add_apply,hp i hi,hq i hi,add_zero]

theorem InBand.h1 (hp : InBand n p) : H1 p := by
  refine summable_of_ne_finset_zero (s := cut n) fun i hi => ?_
  simp [modeCost,amplitudes,hp i hi]

theorem InBand.square (hp : InBand n p) : sharpMass n p = ‖p‖^2 := by
  refine Eq.trans ?_ (phase_square p).tsum_eq
  exact (tsum_eq_sum fun i hi => by simp [hp i hi]).symm

theorem diskPhase_norm (n : ℕ) (p : Phase) : ‖diskPhase n p‖ ≤ ‖p‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _)
  rw [← (diskPhase_band n p).square,← (phase_square p).tsum_eq]
  exact le_trans (Finset.sum_le_sum fun i hi => (congrArg (· ^ 2) (diskPhase_keep hi p)).le)
    ((phase_square p).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _))

def diskPath (n : ℕ) (X : Trajectory T) : Trajectory T :=
  ⟨_,(diskPhase_cont n).comp X.continuous⟩

end Kawasaki.Energy

