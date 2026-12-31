import Kawasaki.EnergyBandVector
import Mathlib.Analysis.ODE.PicardLindelof

/-! A bounded Lipschitz vector field agreeing with the polynomial vector field up to first exit. -/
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
open scoped NNReal
open Metric
variable {R₀ : ℝ} {F : Modes n × Modes n → Modes n} {v₀ : ℝ → Modes n}

def clipModes (R : ℝ) (x : Modes n) : Modes n := fun i => max (-R) (min (x i) R)

theorem clipModes_eq {x : Modes n} (h : ‖x‖ ≤ R₀) : clipModes R₀ x = x := by
  funext i
  have hi := abs_le.mp ((norm_le_pi_norm x i).trans h)
  rw [clipModes,min_eq_left hi.2,max_eq_right hi.1]

theorem clipModes_bound (h : 0 ≤ R₀) (x : Modes n) : ‖clipModes R₀ x‖ ≤ R₀ := by
  refine (pi_norm_le_iff_of_nonneg h).mpr fun i => abs_le.mpr ⟨le_max_left _ _,?_⟩
  exact max_le (by linarith) (min_le_right _ _)

theorem clipModes_lip (n : ℕ) (R : ℝ) : LipschitzWith 1 (clipModes (n := n) R) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one,one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  have he : LipschitzWith 1 (fun t : ℝ => max (-R) (min t R)) := by
    simpa using (LipschitzWith.const (-R)).max
      ((LipschitzWith.id (α := ℝ)).min (LipschitzWith.const R))
  exact (LipschitzWith.dist_le_mul he (x i) (y i)).trans
    (by simpa using dist_le_pi_dist x y i)

def boundedSpeed (R : ℝ) (F : Modes n × Modes n → Modes n) (v : ℝ → Modes n)
    (t : ℝ) (x : Modes n) := F (clipModes R x,v t)

theorem bounded_field (hF : ContDiff ℝ 1 F) (hv : Continuous v₀)
    (hR : 0 ≤ R₀) (T : ℝ) : ∃ L K : ℝ≥0,
    (∀ s ∈ Icc 0 T, ∀ x, ‖boundedSpeed R₀ F v₀ s x‖ ≤ L) ∧
    ∀ s ∈ Icc 0 T, LipschitzWith K (boundedSpeed R₀ F v₀ s) := by
  have ha := (isCompact_closedBall (0 : Modes n) R₀).prod ((isCompact_Icc (a := (0:ℝ)) (b := T)).image hv)
  obtain ⟨L,hL⟩ := ha.exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact ha
    hF.locallyLipschitz.locallyLipschitzOn
  have hm (s) (hs : s ∈ Icc 0 T) (x : Modes n) :
      (clipModes R₀ x,v₀ s) ∈ closedBall 0 R₀ ×ˢ (v₀ '' Icc 0 T) :=
    ⟨by rw [Metric.mem_closedBall,dist_zero_right]; exact clipModes_bound hR x,mem_image_of_mem _ hs⟩
  refine ⟨⟨max L 0,le_max_right _ _⟩,K,fun s hs x => (hL _ (hm s hs x)).trans (le_max_left _ _),?_⟩
  intro s hs
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  refine (hK.dist_le_mul _ (hm s hs x) _ (hm s hs y)).trans ?_
  have he := (clipModes_lip n R₀).dist_le_mul x y
  rw [NNReal.coe_one,one_mul] at he
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  exact mul_le_mul_of_nonneg_left he K.coe_nonneg

end Kawasaki.Energy

