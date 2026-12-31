import Kawasaki.ControlTensor

/-! Finite linearity of integration against the same jump measure and the same compensator. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I}
    {a b t T C : ℝ} {w : Ω}
variable {ι : Type} [Fintype ι] {U : ι → Marked Ω I} {f : ι → I × ℝ → ℝ}

def combineMark (c : ι → ℝ) (U : ι → Marked Ω I) : Marked Ω I :=
  fun t w i => ∑ x, c x * U x t w i

def detMark (Ω : Type) (f : I × ℝ → ℝ) : Marked Ω I := fun t _ i => f (i,t)

omit [Fintype I] in
theorem det_pred [MeasurableSpace I] {g : I × ℝ → ℝ} (hg : Measurable g)
    (𝓕 : Filtration ℝ m) (a : ℝ) : PredictableMark 𝓕 a (detMark Ω g) := by
  intro i
  have ht : Pred 𝓕 a (fun t _ => t) :=
    (pred_iff _ _ _).mpr (predictable_continuous (fun _ => stronglyMeasurable_const)
      (fun _ => continuous_id) _)
  exact ht.comp (hg.comp (measurable_const.prodMk measurable_id))

omit [Fintype I] in
theorem combine_pred {𝓕 : Filtration ℝ m} (hm : ∀ x, PredictableMark 𝓕 a (U x))
    (c : ι → ℝ) : PredictableMark 𝓕 a (combineMark c U) :=
  fun i => Pred.finset univ (F := fun x t w => c x * U x t w i)
    fun x _ => (Pred.const _).mul (hm x i)

namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)
    (hm : ∀ x, PredictableMark h.past a (U x)) (he : ∀ x, MarkEnvelope μ a b (U x))
include hm he

theorem combine_cost (c : ι → ℝ) (w : Ω) :
    J.compensating X label (combineMark c U) a b w =
      ∑ x, c x * J.compensating X label (U x) a b w := by
  have hi x (_ : x ∈ univ) := (h.charge_integrable label (hm x) (he x) le_rfl w).const_mul (c x)
  unfold compensating
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum _ hi]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [charge,combineMark,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem combine_integral (c : ι → ℝ) (w : Ω) :
    h.compensated label (combineMark c U) a b w =
      ∑ x, c x * h.compensated label (U x) a b w := by
  simp only [compensated,h.combine_cost label hm he,jumping,StepPath.jumpSum,combineMark,
    mul_sub,mul_sum,sum_sub_distrib]
  rw [sum_comm]

theorem combine_left (c : ι → ℝ) (w : Ω) :
    h.leftComp label (combineMark c U) a b w =
      ∑ x, c x * h.leftComp label (U x) a b w := by
  simp only [leftComp,h.combine_cost label hm he,leftJumps,StepPath.beforeSum,combineMark,
    mul_sub,mul_sum,sum_sub_distrib]
  rw [sum_comm]

end Chain

end Kawasaki.JumpSystem

