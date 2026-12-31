import Kawasaki.StepWindow

/-! Countable compact cover for the observed paths of a finite-state
chain. All observations are permitted to identify different states. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki
open JumpSystem
variable {S E : Type} [NormedAddCommGroup E] {T : ℝ}

abbrev StepData (S : Type) := Σ m : ℕ, ℕ × S × S × (Fin m → S × S)

def stepSet (T : ℝ) (F : S → E) (p : StepData S) : Set (DPath T E) :=
  jumpChart T (F p.2.2.1) (F p.2.2.2.1)
    (fun i => F (p.2.2.2.2 i).1 - F (p.2.2.2.2 i).2) '' knots T (1/(p.2.1+1)) p.1

theorem stepSet_compact (T : ℝ) (F : S → E) (p : StepData S) :
    IsCompact (stepSet T F p) := jumpChart_compact _ _ _ _ (by positivity)

variable [Fintype S] [NormedSpace ℝ E]

theorem JumpSystem.StepPath.in_chart {w : ℝ → S} (h : StepPath w) (T : ℝ) (F : S → E) :
    ∃ p, h.window T F ∈ stepSet T F p := by
  let s := h.inside T
  let u := s.orderEmbOfFin (show s.card = s.card from rfl)
  have hi (i) : 0 < u i ∧ u i < T := h.inside_mem (s.orderEmbOfFin_mem _ _)
  obtain ⟨n,hn⟩ := inside_separated u.strictMono hi
  refine ⟨⟨s.card,n,w 0,w T,fun i => (w (u i),h.pre (u i))⟩,u,hn,?_⟩
  apply DPath.ext
  intro t
  change stair T (F (w 0)) (F (w T)) (fun i => F (w (u i))-F (h.pre (u i))) u t = F (w t)
  unfold stair
  rcases t.property.2.eq_or_lt with ht|ht
  · rw [if_neg ht.not_lt,ht]
  rw [if_pos ht]
  have he := h.partial_jumps F t.property.1 ht
  change (∑ r ∈ s, if r ≤ (t:ℝ) then F (w r) - F (h.pre r) else 0) = _ at he
  have hh : univ.image u = s := s.image_orderEmbOfFin_univ _
  rw [← hh,sum_image u.injective.injOn] at he
  rw [he,add_sub_cancel]

namespace JumpSystem.Chain
variable {B Ω : Type} [Fintype B] {J : JumpSystem S B} {ℓ : J.Schedule}
    {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S} (h : Chain ℓ μ X)

def window (T : ℝ) (F : S → E) (w : Ω) := (h.regular w).window T F

omit [NormedSpace ℝ E] in
@[simp] theorem window_eval (T : ℝ) (F : S → E) (w : Ω) (t : Window T) :
    h.window T F w t = F (X t w) := rfl

theorem measurable_window [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (hT : 0 ≤ T) (F : S → E) : Measurable (h.window T F) := by
  apply DPath.measurable_of_charts hT (stepSet_compact T F) (fun w => (h.regular w).in_chart T F)
  intro t
  letI : MeasurableSpace S := ⊤
  letI : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  exact (measurable_of_countable F).comp (h.measurable t)

end JumpSystem.Chain
end Kawasaki
