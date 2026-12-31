import Kawasaki.MeshDynkin

/-! Freezing the first argument of a two-state rate at grid
endpoints costs at most a constant times the mesh and jump count. -/
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S}
    {a b s t : ℝ}

def diagonal (J : JumpSystem S B) (G : S → S → ℝ) (x : S) := J.L (G x) x

namespace Chain
variable (h : Chain ℓ μ X)
include h

theorem freeze_one (hst : s ≤ t) (G : S → S → ℝ) (w : Ω) :
    |occupation X (J.L (G (X s w))) s t w - occupation X (J.diagonal G) s t w| ≤
      (h.regular w).jumpSum s t (fun _ => (‖fun x => J.L (G x)‖ + ‖J.diagonal G‖)*(t-s)) := by
  rcases ((h.regular w).jumps s t).eq_empty_or_nonempty with he|⟨u,hu⟩
  · have heq : occupation X (J.L (G (X s w))) s t w = occupation X (J.diagonal G) s t w := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hst]
      intro r hr
      have hj := (h.regular w).jumps_subset (le_refl s) hr.2
      rw [he,subset_empty] at hj
      have hw : X r w = X s w := (h.regular w).constant hr.1 hj
      simp only [diagonal,hw]
    simp [heq,StepPath.jumpSum,he]
  let C := ‖fun x => J.L (G x)‖ + ‖J.diagonal G‖
  apply le_trans _ (single_le_sum (f := fun _ => C*(t-s))
    (fun _ _ => mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (sub_nonneg.mpr hst)) hu)
  rw [← Real.norm_eq_abs]
  refine (norm_sub_le _ _).trans ((add_le_add (occupation_bound _ _ _ _ _)
    (occupation_bound _ _ _ _ _)).trans ?_)
  rw [abs_of_nonneg (sub_nonneg.mpr hst),← add_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add (norm_le_pi_norm
    (fun x => J.L (G x)) (X s w)) le_rfl) (sub_nonneg.mpr hst)

theorem freeze_error (hab : a ≤ b) (G : S → S → ℝ) (w : Ω) (n : ℕ) :
    |timeSum a b n (fun s t => occupation X (J.L (G (X s w))) s t w) -
       occupation X (J.diagonal G) a b w| ≤
      (‖fun x => J.L (G x)‖ + ‖J.diagonal G‖) * gap a b n * h.jumpCount a b w := by
  have he := timeSum_telescope hab n (fun s t => occupation X (J.diagonal G) s t w)
    (by simp [occupation]) (fun _ _ _ _ _ => (h.occupation_add _ _ _ _ w).symm)
  dsimp only at he
  rw [← he,← h.jumpSum_const,← (h.regular w).total hab n,timeSum,timeSum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have hf := h.freeze_one (node_bounds hab hi).2.1 G w
  rw [node_sub] at hf
  exact hf

theorem freeze_limit (hab : a ≤ b) (G : S → S → ℝ) (w : Ω) :
    Tendsto (fun n => timeSum a b n (fun s t => occupation X (J.L (G (X s w))) s t w))
      atTop (𝓝 (occupation X (J.diagonal G) a b w)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he := ((gap_limit a b).const_mul (‖fun x => J.L (G x)‖ + ‖J.diagonal G‖)).mul_const
    (h.jumpCount a b w)
  rw [mul_zero,zero_mul] at he
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
    rw [Real.norm_eq_abs]; exact h.freeze_error hab G w n) he

end Chain
end Kawasaki.JumpSystem

