import Kawasaki.Reversal

/-! Full finite-dimensional uniqueness for the prescribed Markov data.
Transfer to all joint observations, not just single-time marginals. -/
open MeasureTheory Finset
noncomputable section
namespace Kawasaki.JumpSystem.RawChain
variable {S B Ω Ω' : Type} [Fintype S] [Fintype B] [Nonempty S]
    {J : JumpSystem S B} {ℓ : J.Schedule}
    {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ → Ω → S}
    {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν] {Y : ℝ → Ω' → S}

theorem reads_step [DecidableEq S] (h : RawChain ℓ μ X) {t r : ℝ} {D : Finset ℝ} {H : (ℝ → S) → ℝ}
    (hr : r ∈ D) (hm : ∀ u ∈ D, u ≤ r) (ht : r < t) (hh : Reads (insert t D) H) :
    (∫ w, H (fun v => X v w) ∂μ) =
      ∑ x, ∫ w, H (Function.update (fun v => X v w) t x) *
        J.P (ℓ.clock t - ℓ.clock r) (point x) (X r w) ∂μ := by
  classical
  let A (x : S) (w : ℝ → S) := H (Function.update w t x)
  have hA (x : S) : OnPast (insert t D) r (A x) := fun w v he =>
    hh.earlier x w v (fun z hz => he z (mem_insert_of_mem hz) (hm z hz))
  have hI (x : S) : Integrable (fun w => A x (fun v => X v w)*point x (X t w)) μ := by
    apply h.integrable_reads (D := insert t D) (H := fun w => A x w*point x (w t))
    intro w v he
    dsimp only [A]
    exact congrArg₂ (· * ·) (hh.earlier x w v (fun z hz => he z (mem_insert_of_mem hz)))
      (congrArg (point x) (he t (mem_insert_self _ _)))
  have he (w : Ω) : H (fun v => X v w) =
      ∑ x, A x (fun v => X v w)*point x (X t w) := by simp [A,point,mul_ite]
  conv_lhs => simp only [he]
  rw [integral_finset_sum _ (fun x _ => hI x)]
  exact sum_congr rfl fun x _ =>
    (h.laws (insert t D)).markov r (mem_insert_of_mem hr) t (mem_insert_self _ _) ht _ (hA x) _

theorem joint_law (h : RawChain ℓ μ X) (g : RawChain ℓ ν Y) (D : Finset ℝ)
    (H : (ℝ → S) → ℝ) (hh : Reads D H) :
    (∫ w, H (fun t => X t w) ∂μ) = ∫ w, H (fun t => Y t w) ∂ν := by
  classical
  induction D using Finset.induction_on_max generalizing H with
  | h0 =>
    have he (w : ℝ → S) : H w = H (fun _ => Classical.arbitrary S) :=
      hh _ _ (by simp)
    rw [integral_congr_ae (ae_of_all _ fun w => he (fun t => X t w)),
      integral_congr_ae (ae_of_all _ fun w => he (fun t => Y t w))]
    simp
  | step t D ht ih =>
    rcases D.eq_empty_or_nonempty with rfl|hD
    · let F (x : S) := H (fun _ => x)
      have he (w : ℝ → S) : H w = F (w t) := hh _ _ fun r hr => by simp at hr; rw [hr]
      rw [integral_congr_ae (ae_of_all _ fun w => he (fun t => X t w)),
        integral_congr_ae (ae_of_all _ fun w => he (fun t => Y t w)),h.marginal t F,g.marginal t F]
    let r := D.max' hD
    have hr : r ∈ D := D.max'_mem _
    have hm : ∀ u ∈ D, u ≤ r := fun u hu => D.le_max' u hu
    rw [h.reads_step hr hm (ht _ hr) hh,g.reads_step hr hm (ht _ hr) hh]
    apply sum_congr rfl
    intro x _
    apply ih (fun w => H (Function.update w t x) * J.P (ℓ.clock t - ℓ.clock r) (point x) (w r))
    intro w v he
    dsimp only
    exact congrArg₂ (· * ·) (hh.earlier x w v he) (congrArg _ (he r hr))

theorem observe {ι : Type*} [Fintype ι] (h : RawChain ℓ μ X) (g : RawChain ℓ ν Y)
    (t : ι → ℝ) (F : (ι → S) → ℝ) :
    (∫ w, F (fun i => X (t i) w) ∂μ) = ∫ w, F (fun i => Y (t i) w) ∂ν :=
  h.joint_law g (univ.image t) (fun w => F (fun i => w (t i))) (fun _ _ he =>
    congrArg F (funext fun i => he (t i) (mem_image_of_mem t (mem_univ _))))

theorem shift_raw {p : S → ℝ} {hsym : J.Symmetric p} {hp : ∀ x, 0 ≤ p x} {h1 : ∑ x, p x = 1}
    (h : RawChain (stationary hsym hp h1) μ X) (a : ℝ) :
    RawChain (stationary hsym hp h1) μ (fun t => X (a+t)) := by
  simpa only [zero_sub,sub_neg_eq_add] using (h.reverse_raw a).reverse_raw 0

end Kawasaki.JumpSystem.RawChain
