import Kawasaki.Resolvent
import Kawasaki.FiniteMoments

/-! Algebra of the dual norm in §5, including the bound for a normalized grid sum. -/
open Finset Real
noncomputable section
namespace Kawasaki.Kac
variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]
  (k : Kac I) (β : ℝ) (m : ℤ) (e : B → I × I) {α : ℝ}

theorem resNorm_smul (hα : 0 < α) (c : ℝ) (F : Config I → ℝ) :
    k.resNorm β m e α (c • F) = |c| * k.resNorm β m e α F := by
  apply le_antisymm
  · apply k.resNorm_le β m e α hα
    intro g hg
    have h : k.pair β m (c • F) g = c * k.pair β m F g := by
      simp only [pair, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [h, abs_mul]
    exact mul_le_mul_of_nonneg_left (k.resNorm_test β m e α hα F g hg) (abs_nonneg _)
  obtain ⟨g,hg,he⟩ := (k.res_max β m e α hα F).1
  have h : k.pair β m (c • F) g = c * k.pair β m F g := by
    simp only [pair, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [k.resNorm_eq β m e α hα F, he, ← abs_mul, ← h]
  exact k.resNorm_test β m e α hα _ g hg

theorem resNorm_add (hα : 0 < α) (F H : Config I → ℝ) :
    k.resNorm β m e α (F + H) ≤ k.resNorm β m e α F + k.resNorm β m e α H := by
  apply k.resNorm_le β m e α hα
  intro g hg
  have h : k.pair β m (F + H) g = k.pair β m F g + k.pair β m H g := by
    simp only [pair, Pi.add_apply, mul_add, add_mul, sum_add_distrib]
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add (k.resNorm_test β m e α hα F g hg)
    (k.resNorm_test β m e α hα H g hg))

theorem resNorm_sub (hα : 0 < α) (F H : Config I → ℝ) :
    k.resNorm β m e α (F - H) ≤ k.resNorm β m e α F + k.resNorm β m e α H := by
  have h := k.resNorm_add β m e hα F ((-1:ℝ) • H)
  rw [k.resNorm_smul β m e hα, abs_neg, abs_one, one_mul, neg_one_smul] at h
  rwa [sub_eq_add_neg]

theorem resNorm_sum (hα : 0 < α) {J : Type*} (s : Finset J) (F : J → Config I → ℝ) :
    k.resNorm β m e α (∑ j ∈ s, F j) ≤ ∑ j ∈ s, k.resNorm β m e α (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [k.resNorm_eq β m e α hα, pair]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (k.resNorm_add β m e hα _ _).trans (add_le_add_right ih _)

theorem resNorm_rms (hα : 0 < α) (F : Config I → ℝ) :
    k.resNorm β m e α F ≤ rms (k.gibbs β m) F := by
  simpa only [rms, pair_sq] using k.resNorm_le_L2 β m e α hα F

theorem resNorm_average [Nonempty I] (hα : 0 < α) (φ : I → ℝ) (hφ : ∀ x, |φ x| ≤ 1)
    (F : I → Config I → ℝ) {W : Config I → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hF : ∀ x σ, |F x σ| ≤ R * |W σ|) :
    k.resNorm β m e α (fun σ => (∑ x, φ x * F x σ) / Fintype.card I) ≤
      R * rms (k.gibbs β m) W := by
  apply (k.resNorm_rms β m e hα _).trans
  apply rms_dominate (k.gibbs_nonneg β m) hR
  intro σ
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum
    (g := fun _ => R * |W σ|) (fun x _ => ?_)) ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hφ _)).trans (hF x σ)
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

end Kawasaki.Kac

