import Kawasaki.MarkRate
import Kawasaki.AllowedJumps

/-! Marking a jump by its pair of states recovers the Dynkin
martingale of an arbitrary observable. -/
open MeasureTheory Real Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {a b p V U : ℝ}

def diffMark (f : S → ℝ) : Marked Ω (S × S) := fun _ _ i => f i.2 - f i.1

omit [Fintype S] in
theorem diffMark_pred (𝓕 : Filtration ℝ m) (a : ℝ) (f : S → ℝ) :
    PredictableMark 𝓕 a (diffMark f) := fun _ => Pred.const _

theorem diffMark_bound (f : S → ℝ) : MarkBound (Ω := Ω) (diffMark f) (2*‖f‖) := by
  intro _ _ i
  rw [diffMark,← norm_eq_abs,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))

theorem diff_charge (J : JumpSystem S B) (f : S → ℝ) (x : S) (g : ℝ → ℝ) (hg : g 0 = 0) :
    J.charge Prod.mk x (fun i => g (f i.2 - f i.1)) =
      ∑ z, J.rate x z * g (f (J.dest x z)-f x) := by
  rw [charge_eq]
  apply sum_congr rfl
  intro z _
  split
  · rename_i he; rw [← he,sub_self,hg]
  · rfl

theorem Dynkin_charge (J : JumpSystem S B) (f : S → ℝ) (x : S) :
    J.charge Prod.mk x (fun i => f i.2 - f i.1) = J.L f x :=
  (J.diff_charge f x id rfl).trans (J.L_apply f x).symm

theorem square_charge (J : JumpSystem S B) (f : S → ℝ) (x : S) :
    J.charge Prod.mk x (fun i => (f i.2 - f i.1)^2) = J.bracket f f x := by
  rw [J.diff_charge f x (fun u => u^2) (by simp)]
  simp only [bracket,sq,mul_assoc]

theorem power_charge (J : JumpSystem S B) (f : S → ℝ) (x : S) (hp : 2 ≤ p)
    (hU : 0 ≤ U) (hv : J.bracket f f x ≤ V) (hu : ∀ z, |f (J.dest x z)-f x| ≤ U) :
    J.charge Prod.mk x (fun i => |f i.2 - f i.1|^p) ≤ V * U^(p-2) := by
  · apply le_trans _ (mul_le_mul_of_nonneg_right hv (rpow_nonneg hU (p-2)))
    rw [J.diff_charge f x (fun u => |u|^p) (by simp only [abs_zero,zero_rpow (by linarith : p ≠ 0)]),
      bracket,sum_mul]
    apply sum_le_sum
    intro i _
    rw [power_step (abs_nonneg _) hp,sq_abs]
    convert mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) (hu i) (sub_nonneg.mpr hp))
        (sq_nonneg (f (J.dest x i)-f x))) (J.nonneg x i) using 1 <;> ring

namespace Chain
variable (h : Chain ℓ μ X) (f : S → ℝ)

theorem as_mark : h.compensated Prod.mk (diffMark f) a = J.dynkin X f a := by
  funext t w
  rcases le_total a t with ht|ht
  · rw [dynkin_of_le ht,compensated,jumping,compensating,occupation,intervalIntegral.integral_of_le ht]
    apply congrArg₂ (· - ·)
    · exact (h.regular w).telescope ht f
    · exact setIntegral_congr_fun measurableSet_Ioc fun _ _ => J.Dynkin_charge f _
  rw [h.compensated_before _ _ ht]
  rcases ht.eq_or_lt with he|he
  · simp [he]
  simp [dynkin,he.not_ge]

variable [Nonempty S] [IsProbabilityMeasure μ]

include h in
theorem martmax (hr : ℓ.Runs a) (hab : a ≤ b) (hp : 2 ≤ p) (hv : 0 ≤ V) (hu : 0 ≤ U)
    (he : ∀ᵐ w ∂μ, ∀ t ∈ Set.Ioc a b,
      J.bracket f f (X t w) ≤ V ∧ ∀ z, |f (J.dest (X t w) z) - f (X t w)| ≤ U) :
    (∫ w, peak (J.dynkin X f a) a b w ^ p ∂μ) ≤
      maximalCost p * (((b-a)*V)^(p/2) + (b-a)*V*U^(p-2)) := by
  rw [← h.as_mark f]
  apply h.mark_maximal_rate Prod.mk (diffMark_pred _ _ _) (by positivity) (diffMark_bound f)
    hr hab hp hv hu
  filter_upwards [he] with w hw t ht
  exact ⟨(J.square_charge f _).le.trans (hw t ht).1,J.power_charge f _ hp hu (hw t ht).1 (hw t ht).2⟩

end Chain
end Kawasaki.JumpSystem

