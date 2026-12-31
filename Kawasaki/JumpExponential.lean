import Kawasaki.UniformTimes
import Kawasaki.FiniteObservation

/-! Exponential moments for changes on any finite mesh. -/
open MeasureTheory Real Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] [DecidableEq S]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ → Ω → S}
    {s t θ : ℝ}

theorem exp_change (J : JumpSystem S B) (hθ : 0 ≤ θ) (hst : s ≤ t) (ℓ : J.Schedule) (x : S) :
    J.P (ℓ.clock t - ℓ.clock s) (fun y => exp (θ * changed x y)) x ≤
      exp ((exp θ-1)*J.ceiling*(t-s)) := by
  have he : (fun y => exp (θ * changed x y)) = (fun _ => exp θ) - (exp θ-1) • point x := by
    funext y
    by_cases h : x = y
    · subst y; simp [changed,point]
    simp [changed,point,h,Ne.symm h]
  rw [he,map_sub,map_smul,P_const,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have hc := (J.chance_of_change (sub_nonneg.mpr (ℓ.mono hst)) x).trans
    (mul_le_mul_of_nonneg_left (ℓ.short _ _ hst) J.ceiling_nonneg)
  have hh := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr (one_le_exp hθ))
  unfold transition at hh
  exact le_trans (by linarith : _ ≤ (exp θ-1)*J.ceiling*(t-s)+1) (add_one_le_exp _)

namespace RawChain
variable [Nonempty S] (h : RawChain ℓ μ X)
include h

theorem pair_past {D : Finset ℝ} {H : (ℝ → S) → ℝ}
    (hH : OnPast D s H) (hst : s ≤ t) (g : S → S → ℝ) :
    (∫ w, H (fun u => X u w)*g (X s w) (X t w) ∂μ) =
    ∫ w, H (fun u => X u w)*J.P (ℓ.clock t-ℓ.clock s) (g (X s w)) (X s w) ∂μ := by
  let E := insert s (insert t D)
  have hs : s ∈ E := by simp [E]
  have ht : t ∈ E := by simp [E]
  let A (x : S) (w : ℝ → S) := H w * point x (w s)
  have hA (x : S) : OnPast E s (A x) := fun w v he => congrArg₂ (· * ·)
    (hH w v (fun r hr => he r (mem_insert_of_mem (mem_insert_of_mem hr))))
    (congrArg _ (he _ hs le_rfl))
  have hi (x : S) (u : ℝ) (hu : u ∈ E) (f : S → ℝ) :
      Integrable (fun w => A x (fun v => X v w) * f (X u w)) μ :=
    h.integrable_reads (D := E) (H := fun w => A x w * f (w u))
      (fun w v he => congrArg₂ (· * ·) (hA x w v (fun r hr _ => he r hr)) (congrArg f (he u hu)))
  have he (w : Ω) (u : ℝ) (f : S → S → ℝ) :
      H (fun v => X v w)*f (X s w) (X u w) =
        ∑ x, A x (fun v => X v w)*f x (X u w) := by
    simp [A,point,mul_ite,ite_mul]
  conv_lhs => simp only [he _ t g]
  conv_rhs => simp only [he _ s (fun x => J.P (ℓ.clock t-ℓ.clock s) (g x))]
  rw [integral_finset_sum _ (fun x _ => hi x t ht (g x)),
    integral_finset_sum _ (fun x _ => hi x s hs _)]
  exact sum_congr rfl fun x _ => (h.laws E).markov_le hs ht hst (hA x) (g x)

theorem exp_step {D : Finset ℝ} {H : (ℝ → S) → ℝ} (hH : OnPast D s H)
    (hp : ∀ w, 0 ≤ H w) (hst : s ≤ t) (hθ : 0 ≤ θ) :
    (∫ w, H (fun u => X u w)*exp (θ*changed (X s w) (X t w)) ∂μ) ≤
      (∫ w, H (fun u => X u w) ∂μ) * exp ((exp θ-1)*J.ceiling*(t-s)) := by
  rw [h.pair_past hH hst (fun x y => exp (θ*changed x y)),← integral_mul_const]
  apply integral_mono
  · apply h.integrable_reads (D := insert s D) (H := fun w => H w *
      J.P (ℓ.clock t-ℓ.clock s) (fun y => exp (θ*changed (w s) y)) (w s))
    intro w v he
    simp only [hH w v (fun z hz _ => he z (mem_insert_of_mem hz)),he _ (mem_insert_self _ _)]
  · exact (h.integrable_reads (D := D) (H := H)
      fun w v he => hH w v fun r hr _ => he r hr).mul_const _
  · exact fun w => mul_le_mul_of_nonneg_left (J.exp_change hθ hst ℓ _) (hp _)

end RawChain
end Kawasaki.JumpSystem

