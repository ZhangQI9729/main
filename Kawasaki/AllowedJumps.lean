import Kawasaki.MarkQuadratic

/-! The chain makes only transitions with strictly positive intensity,
simultaneously at every random jump time. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {a b : ℝ}

def Allowed (J : JumpSystem S B) (x y : S) :=
  ∃ z : B, 0 < J.rate x z ∧ J.dest x z = y

open scoped Classical in
def forbidden (J : JumpSystem S B) (x y : S) : ℝ :=
  if x = y ∨ J.Allowed x y then 0 else 1

omit [Fintype S] [Fintype B] in
theorem forbidden_self (J : JumpSystem S B) (x : S) : J.forbidden x x = 0 := by simp [forbidden]

omit [Fintype S] [Fintype B] in
theorem forbidden_nonneg (J : JumpSystem S B) (x y : S) : 0 ≤ J.forbidden x y := by
  unfold forbidden; split <;> norm_num

theorem forbidden_zero (J : JumpSystem S B) (x : S) : J.diagonal J.forbidden x = 0 := by
  rw [diagonal_eq J _ J.forbidden_self]
  apply sum_eq_zero
  intro z _
  rcases (J.nonneg x z).eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
  rw [forbidden,if_pos (Or.inr (show J.Allowed x (J.dest x z) from ⟨z,hz,rfl⟩)),mul_zero]

namespace Chain
variable (h : Chain ℓ μ X)

def Admissible (a : ℝ) (w : Ω) :=
  ∀ t, a < t → h.leftState t w ≠ X t w → J.Allowed (h.leftState t w) (X t w)

theorem allowed_on [IsProbabilityMeasure μ] [Nonempty S] (hr : ℓ.Runs a) (hab : a ≤ b) :
    ∀ᵐ w ∂μ, ∀ t ∈ (h.regular w).jumps a b, J.Allowed (h.leftState t w) (X t w) := by
  classical
  have he := h.state_compensation hr hab MeasurableSet.univ J.forbidden J.forbidden_self
  simp only [setIntegral_univ,occupation,J.forbidden_zero,intervalIntegral.integral_zero,integral_zero] at he
  have hp (w : Ω) : 0 ≤ h.stateSum a b J.forbidden w :=
    sum_nonneg fun _ _ => J.forbidden_nonneg _ _
  have ha := (integral_eq_zero_iff_of_nonneg hp
    (h.stateSum_allLp hab J.forbidden J.forbidden_self).integrable).mp he
  filter_upwards [ha] with w hw t ht
  by_contra hne
  have hu := single_le_sum (f := fun r => J.forbidden (h.leftState r w) (X r w))
    (fun _ _ => J.forbidden_nonneg _ _) ht
  have hn : h.leftState t w ≠ X t w := ((h.regular w).mem_jumps.mp ht).2
  have hle := hu.trans (show h.stateSum a b J.forbidden w ≤ 0 from hw.le)
  simp [forbidden,hn,hne] at hle
  exact one_pos.not_ge hle

theorem allowed [IsProbabilityMeasure μ] [Nonempty S] (hr : ℓ.Runs a) :
    ∀ᵐ w ∂μ, h.Admissible a w := by
  have he (n : ℕ) := h.allowed_on hr (le_max_left a (n:ℝ))
  filter_upwards [ae_all_iff.mpr he] with w hw t ht hn
  obtain ⟨n,hn'⟩ := exists_nat_gt t
  exact hw n t ((h.regular w).mem_jumps.mpr ⟨⟨ht,le_max_of_le_right hn'.le⟩,hn⟩)

end Chain
namespace StepPath
variable {w : ℝ → S} (h : StepPath w)

omit [Fintype S] in
theorem telescope (hab : a ≤ b) (f : S → ℝ) :
    h.jumpSum a b (fun t => f (w t)-f (h.pre t)) = f (w b) - f (w a) := by
  obtain ⟨n,hn⟩ := (h.recover hab (fun x y => f y - f x) (fun _ => sub_self _)).exists
  exact hn.symm.trans (timeSum_telescope hab n (fun s t => f (w t)-f (w s))
    (sub_self _) (fun _ _ _ _ _ => by ring))

end StepPath
end Kawasaki.JumpSystem

