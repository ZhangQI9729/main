import Kawasaki.JumpExponential
import Kawasaki.Doob

/-! Exponential moments of the actual number of jumps by Fatou. -/
open MeasureTheory Real Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S}
    {a b θ : ℝ}

namespace RawChain
variable [DecidableEq S]

def expCost (θ : ℝ) (t : ℕ → ℝ) (n : ℕ) (w : ℝ → S) :=
  exp (θ * ∑ i ∈ range n, (changed (w (t i)) (w (t (i+1))):ℝ))

omit [Fintype S] in
theorem expCost_past (θ : ℝ) {t : ℕ → ℝ} (ht : Monotone t) (n : ℕ) :
    OnPast ((range (n+1)).image t) (t n) (expCost (S := S) θ t n) := by
  intro w v he
  have hz (i : ℕ) (hi : i ≤ n) : w (t i) = v (t i) :=
    he _ (mem_image_of_mem t (mem_range.mpr (Nat.lt_succ_of_le hi))) (ht hi)
  exact congrArg (fun z => exp (θ*z)) (sum_congr rfl fun i hi => by
    have hl : i < n := mem_range.mp hi
    rw [hz i hl.le,hz (i+1) hl])

variable [IsProbabilityMeasure μ] [Nonempty S] (h : RawChain ℓ μ X)
include h

theorem exp_partition (hθ : 0 ≤ θ) {t : ℕ → ℝ} (ht : Monotone t) (n : ℕ) :
    (∫ w, expCost θ t n (fun s => X s w) ∂μ) ≤ exp ((exp θ-1)*J.ceiling*(t n-t 0)) := by
  induction n with
  | zero => simp [expCost]
  | succ n ih =>
    have he (w : ℝ → S) : expCost θ t (n+1) w = expCost θ t n w *
        exp (θ*changed (w (t n)) (w (t (n+1)))) := by
      rw [expCost,sum_range_succ,mul_add,exp_add]; rfl
    simp_rw [he]
    refine (h.exp_step (expCost_past θ ht n) (fun _ => (exp_pos _).le) (ht (Nat.le_succ n)) hθ).trans ?_
    apply (mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))

omit [DecidableEq S] [Nonempty S] [IsProbabilityMeasure μ] in
theorem partition_adapted (hab : a ≤ b) (G : S → S → ℝ) (n : ℕ) :
    Measurable[h.past b] (fun w => timeSum a b n (fun s t => G (X s w) (X t w))) := by
  letI : MeasurableSpace S := ⊤
  letI : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  apply Finset.measurable_fun_sum
  intro i hi
  obtain ⟨_,hu,hv⟩ := node_bounds hab hi
  exact (measurable_of_countable (Function.uncurry G)).comp
    ((h.adapted_state (hu.trans hv)).prodMk (h.adapted_state hv))

end RawChain
namespace Chain
variable (h : Chain ℓ μ X)

def stateSum (a b : ℝ) (G : S → S → ℝ) (w : Ω) :=
  (h.regular w).jumpSum a b fun t => G (h.leftState t w) (X t w)

def jumpCount (a b : ℝ) (w : Ω) := (h.regular w).jumpSum a b fun _ => 1

theorem jumpCount_nonneg (a b : ℝ) (w : Ω) : 0 ≤ h.jumpCount a b w :=
  sum_nonneg fun _ _ => zero_le_one

theorem jumpSum_const (a b : ℝ) (w : Ω) (M : ℝ) :
    (h.regular w).jumpSum a b (fun _ => M) = M * h.jumpCount a b w := by
  simp [StepPath.jumpSum,jumpCount,mul_comm]

theorem count_eq [DecidableEq S] (a b : ℝ) (w : Ω) :
    h.jumpCount a b w = h.stateSum a b (fun x y => (changed x y:ℝ)) w := by
  apply sum_congr rfl
  intro t ht
  simp only [leftState,changed,if_neg ((h.regular w).mem_jumps.mp ht).2,Nat.cast_one]

theorem stateSum_adapted (hab : a ≤ b) (G : S → S → ℝ) (hg : ∀ x, G x x = 0) :
    Measurable[h.past b] (h.stateSum a b G) := by
  classical
  apply @measurable_of_tendsto_metrizable Ω ℝ (h.past b) _ _ _ _ _ _ (h.partition_adapted hab G)
  exact tendsto_pi_nhds.mpr fun w => tendsto_nhds_of_eventually_eq
    ((h.regular w).recover hab G hg)

theorem count_adapted (hab : a ≤ b) : Measurable[h.past b] (h.jumpCount a b) := by
  classical
  rw [funext (h.count_eq a b)]
  exact h.stateSum_adapted hab _ fun x => by simp [changed]

theorem count_exp [IsProbabilityMeasure μ] [Nonempty S] (hab : a ≤ b) (hθ : 0 ≤ θ) :
    Integrable (fun w => exp (θ*h.jumpCount a b w)) μ ∧
    (∫ w, exp (θ*h.jumpCount a b w) ∂μ) ≤ exp ((exp θ-1)*J.ceiling*(b-a)) := by
  classical
  let G : S → S → ℝ := fun x y => changed x y
  have hg : ∀ x, G x x = 0 := by simp [G,changed]
  apply limit_moment (f := fun n w => exp (θ*timeSum a b n (fun s t => G (X s w) (X t w))))
  · exact fun n => (((h.partition_adapted hab G n).mono (h.past.le b) le_rfl).const_mul θ).exp
  · exact fun _ _ => (exp_pos _).le
  · intro n
    have he := RawChain.expCost_past (S := S) θ (node_mono hab n) (n+1)
    exact h.integrable_reads (D := (range (n+2)).image (node a b n))
      (H := RawChain.expCost θ (node a b n) (n+1)) fun w v hu =>
        he w v fun r hr _ => hu r hr
  · intro n
    have he := h.exp_partition hθ (node_mono hab n) (n+1)
    rw [node_final,node_zero] at he
    exact he
  · intro w
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [(h.regular w).recover hab G hg] with n hn
    rw [h.count_eq]
    exact congrArg (fun r => exp (θ*r)) hn

end Chain
end Kawasaki.JumpSystem

