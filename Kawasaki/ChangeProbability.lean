import Kawasaki.TrajectoryLaw

/-! A uniform linear bound for the probability of a change of state. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
  {ℓ : J.Schedule} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → S}
  (h : RawChain ℓ μ X)

variable [DecidableEq S]
def changed (x y : S) : ℕ := if x = y then 0 else 1

omit [Fintype S] in
theorem changed_eq_zero {x y : S} : changed x y = 0 ↔ x = y := by simp [changed]

namespace RawChain
include h

omit [DecidableEq S] in
theorem measurable [MeasurableSpace S] (t : ℝ) : Measurable (X t) :=
  measurable_to_countable' (h.event t)

omit [DecidableEq S] in
theorem marginal (t : ℝ) (f : S → ℝ) :
    ∫ w, f (X t w) ∂μ = ∑ x, ℓ.mass t x * f x :=
  (h.laws {t}).marginal t (mem_singleton_self _) f

omit [DecidableEq S] in
theorem two_time {s t : ℝ} (hst : s ≤ t) (f g : S → ℝ) :
    ∫ w, f (X s w)*g (X t w) ∂μ =
      ∑ x, ℓ.mass s x*(f x*J.P (ℓ.clock t-ℓ.clock s) g x) := by
  have hs : s ∈ ({s,t} : Finset ℝ) := by simp
  have ht : t ∈ ({s,t} : Finset ℝ) := by simp
  have hp : OnPast {s,t} s (fun w => f (w s)) :=
    fun _ _ e => congrArg f (e s hs le_rfl)
  exact ((h.laws _).markov_le hs ht hst hp g).trans
    (h.marginal s (fun x => f x*J.P (ℓ.clock t-ℓ.clock s) g x))

variable [IsProbabilityMeasure μ]

omit [DecidableEq S] in
theorem integrable_pair (s t : ℝ) (f : S × S → ℝ) :
    Integrable (fun w => f (X s w,X t w)) μ := by
  letI : MeasurableSpace S := ⊤
  letI : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  obtain ⟨M,hM⟩ := Finite.bddAbove_range (fun p => ‖f p‖)
  exact Integrable.of_bound
    ((measurable_of_countable f).comp ((h.measurable s).prodMk (h.measurable t))).aestronglyMeasurable
    M (Eventually.of_forall fun w => hM (Set.mem_range_self _))

theorem change_int (s t : ℝ) : Integrable (fun w => (changed (X s w) (X t w):ℝ)) μ :=
  h.integrable_pair s t (fun e => (changed e.1 e.2:ℝ))

theorem change_estimate {s t : ℝ} (hst : s ≤ t) :
    ∫ w, (changed (X s w) (X t w) : ℝ) ∂μ ≤ J.ceiling*(t-s) := by
  let u := ℓ.clock t-ℓ.clock s
  have hu : 0 ≤ u := sub_nonneg.mpr (ℓ.mono hst)
  have he (x y : S) : (changed x y:ℝ) = ∑ z, point z x * (1-point z y) := by
    by_cases hxy : x = y
    · subst y; simp [changed,point,ite_mul]
    · simp [changed,point,hxy,Ne.symm hxy,ite_mul]
  have hh (z : S) : ∫ w, point z (X s w)*(1-point z (X t w)) ∂μ =
      ℓ.mass s z*(1-J.transition u z z) := by
    rw [h.two_time hst (point z) (fun y => 1-point z y)]
    have heq : J.P u (fun y => 1-point z y) = (fun _ => 1) - J.P u (point z) := by
      rw [← J.P_const u 1,← map_sub]; rfl
    change (∑ x, ℓ.mass s x*(point z x * J.P u (fun y => 1-point z y) x)) = _
    rw [heq]
    simp [point,ite_mul,mul_ite,transition]
  simp_rw [he]
  rw [integral_finset_sum _ (fun z _ =>
    h.integrable_pair s t (fun e => point z e.1 * (1-point z e.2)))]
  simp_rw [hh]
  apply (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (J.chance_of_change hu z)
    (ℓ.nonneg s z)).trans
  rw [← sum_mul,ℓ.total,one_mul]
  exact mul_le_mul_of_nonneg_left (ℓ.short _ _ hst) J.ceiling_nonneg

theorem change_measure {s t : ℝ} (hst : s ≤ t) :
    μ.real {w | X s w ≠ X t w} ≤ J.ceiling*(t-s) := by
  have hle := mul_meas_ge_le_integral_of_nonneg (f := fun w => (changed (X s w) (X t w):ℝ))
    (Eventually.of_forall fun w => Nat.cast_nonneg _) (h.change_int s t) 1
  have he : {w | (1:ℝ) ≤ changed (X s w) (X t w)} = {w | X s w ≠ X t w} := by
    ext w; simp only [Set.mem_setOf_eq,changed]
    split <;> simp_all
  rw [one_mul,he] at hle
  exact hle.trans (h.change_estimate hst)

end RawChain
end Kawasaki.JumpSystem
