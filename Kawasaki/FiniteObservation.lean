import Kawasaki.AuxSpin

/-! Eliminate the latest time in a finite trajectory observable
by the forward Markov property. -/
open MeasureTheory Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}

def Reads (D : Finset ℝ) (H : (ℝ → S) → ℝ) : Prop :=
  ∀ w v, (∀ r ∈ D, w r = v r) → H w = H v

omit [Fintype S] in
theorem Reads.earlier {D : Finset ℝ} {H : (ℝ → S) → ℝ} {t : ℝ}
    (hh : Reads (insert t D) H) (x : S) :
    Reads D (fun w => H (Function.update w t x)) := by
  intro w v he
  apply hh; intro u hu
  by_cases hut : u = t
  · subst u; simp
  · rw [Function.update_of_ne hut,Function.update_of_ne hut]
    exact he u ((mem_insert.mp hu).resolve_left hut)

namespace RawChain
variable [IsProbabilityMeasure μ] (h : RawChain ℓ μ X)
include h

theorem integrable_reads [Nonempty S] {D : Finset ℝ} {H : (ℝ → S) → ℝ} (hh : Reads D H) :
    Integrable (fun w => H (fun r => X r w)) μ := by
  classical
  letI : MeasurableSpace S := ⊤
  letI : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  let u (w : Ω) (r : D) := X r w
  let v (y : D → S) (r : ℝ) := if hr : r ∈ D then y ⟨r,hr⟩ else Classical.arbitrary S
  have hE : (fun w => H (fun r => X r w)) = (H ∘ v) ∘ u := by
    funext w
    exact hh _ _ (fun r hr => by simp [v,u,hr])
  rw [hE]
  have hm : Measurable u := measurable_pi_lambda _ fun _ => h.measurable _
  obtain ⟨M,hM⟩ := Finite.bddAbove_range fun y => ‖(H ∘ v) y‖
  exact Integrable.of_bound ((measurable_of_countable _).comp hm).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun w => hM (Set.mem_range_self (u w)))

theorem eliminate [Nonempty S] {D : Finset ℝ} {r t : ℝ}
    (hr : r ∈ D) (hm : ∀ u ∈ D, u ≤ r) (ht : r < t) {H : (ℝ → S) → ℝ}
    (hh : Reads (insert t D) H) :
    ∃ G : (ℝ → S) → ℝ, Reads D G ∧ ∀ u ≤ r, ∀ f : S → ℝ,
      (∫ w, H (fun v => X v w) * f (X u w) ∂μ) =
      ∫ w, G (fun v => X v w) * f (X u w) ∂μ := by
  classical
  let Hx (x : S) (w : ℝ → S) := H (Function.update w t x)
  let P (x : S) := J.P (ℓ.clock t - ℓ.clock r) (point x)
  let G (w : ℝ → S) := ∑ x, Hx x w * P x (w r)
  have hHx (x : S) : Reads D (Hx x) := hh.earlier x
  refine ⟨G,?_,?_⟩
  · intro w v he; unfold G
    exact sum_congr rfl fun x _ => by rw [hHx x w v he,he r hr]
  intro u hu f
  let A (x : S) (w : ℝ → S) := Hx x w * f (w u)
  let E := insert u (insert t D)
  have hA (x : S) : OnPast E r (A x) := by
    intro w v he
    unfold A
    rw [hHx x w v (fun z hz => he z (by simp [E,hz]) (hm z hz)),he u (by simp [E]) hu]
  have hI (x : S) (v : ℝ) (g : S → ℝ) :
      Integrable (fun w => A x (fun z => X z w) * g (X v w)) μ := by
    apply h.integrable_reads (D := insert v E)
      (H := fun w => A x w * g (w v))
    intro w y he
    dsimp only
    rw [hA x w y (fun z hz _ => he z (mem_insert_of_mem hz)),he v (mem_insert_self _ _)]
  have hL (w : ℝ → S) : H w * f (w u) = ∑ x, A x w * point x (w t) := by
    simp [A,Hx,point,mul_ite]
  have hR (w : ℝ → S) : G w * f (w u) = ∑ x, A x w * P x (w r) := by
    unfold G A; rw [sum_mul]
    exact sum_congr rfl fun x _ => by ring
  have heL (w : Ω) := hL (fun z => X z w)
  have heR (w : Ω) := hR (fun z => X z w)
  simp_rw [heL,heR]
  rw [integral_finset_sum _ (fun x _ => hI x t (point x)),
    integral_finset_sum _ (fun x _ => hI x r (P x))]
  exact sum_congr rfl fun x _ => (h.laws E).markov r (by simp [E,hr])
    t (by simp [E]) ht _ (hA x) (point x)

end RawChain
end Kawasaki.JumpSystem
