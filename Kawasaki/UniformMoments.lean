import Kawasaki.UpperMoment

/-! Bounds under varying laws, including iterated cutoff and mesh limits. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
variable {ι ι' : Type} {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
  {l : Filter ι} {l' : Filter ι'} {P : ∀ i, Measure (Ω i)}
  {f g : ∀ i, Ω i → ℝ} {x : ι → ℝ} {t : ℝ} {k : ι' → ι}

def Moments (l : Filter ι) (P : ∀ i, Measure (Ω i)) (f : ∀ i, Ω i → ℝ) :=
  ∀ p : ℕ, 0 < p → ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in l, Upper (P i) (fun w => |f i w|^p) A

def Fading (l : Filter ι) (P : ∀ i, Measure (Ω i)) (f : ∀ i, Ω i → ℝ) :=
  ∀ p : ℕ, 0 < p → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, Upper (P i) (fun w => |f i w|^p) ε

namespace Moments

theorem mono (h : Moments l P f) (he : ∀ᶠ i in l, ∀ᵐ w ∂P i, |g i w| ≤ |f i w|) :
    Moments l P g := by
  intro p hp
  obtain ⟨A,hA,ha⟩ := h p hp
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,he] with i hi h'
  exact hi.mono (h'.mono fun _ hw => pow_le_pow_left₀ (abs_nonneg _) hw p) le_rfl

theorem comp (h : Moments l P f) (hk : Tendsto k l' l) :
    Moments l' (fun i => P (k i)) (fun i w => f (k i) w) := by
  intro p hp
  obtain ⟨A,hA,ha⟩ := h p hp
  exact ⟨A,hA,hk.eventually ha⟩

theorem add (h : Moments l P f) (k : Moments l P g) :
    Moments l P (fun i w => f i w + g i w) := by
  intro p hp
  obtain ⟨A,hA,ha⟩ := h p hp
  obtain ⟨B,hB,hb⟩ := k p hp
  refine ⟨2^p*(A+B),by positivity,?_⟩
  filter_upwards [ha,hb] with i hi hj using hi.add_pow hj

theorem mul (h : Moments l P f) (k : Moments l P g) :
    Moments l P (fun i w => f i w * g i w) := by
  intro p hp
  obtain ⟨A,hA,ha⟩ := h (2*p) (by positivity)
  obtain ⟨B,hB,hb⟩ := k (2*p) (by positivity)
  refine ⟨1*A+1⁻¹*B,by positivity,?_⟩
  filter_upwards [ha,hb] with i hi hj using hi.mul_pow hj one_pos

theorem abs (h : Moments l P f) : Moments l P (fun i w => |f i w|) :=
  h.mono (by simp)

variable [∀ i, IsProbabilityMeasure (P i)]

theorem const (t : ℝ) : Moments l P (fun _ _ => t) := by
  intro p _
  exact ⟨|t|^p+1,by positivity,Eventually.of_forall fun _ =>
    (Upper.const _).increase (le_add_of_nonneg_right zero_le_one)⟩

theorem bound (ht : ∀ᶠ i in l, |x i| ≤ t) : Moments l P (fun i _ => x i) :=
  (const t).mono (ht.mono fun _ hi => ae_of_all _ fun _ => hi.trans (le_abs_self _))

theorem pow (h : Moments l P f) (q : ℕ) : Moments l P (fun i w => f i w ^ q) := by
  induction q with
  | zero => simpa using (const 1 : Moments l P _)
  | succ q ih => simp only [pow_succ]; exact ih.mul h

theorem of_large (h : ∀ q : ℕ, ∃ p : ℕ, q ≤ p ∧ ∃ A : ℝ, 0 < A ∧
    ∀ᶠ i in l, Upper (P i) (fun w => |f i w|^p) A) : Moments l P f := by
  intro q _
  obtain ⟨p,hp,A,hA,ha⟩ := h q
  exact ⟨1+A,by positivity,ha.mono fun _ hi => hi.lower hp⟩

theorem sum {α : Type} (s : Finset α) {F : α → ∀ i, Ω i → ℝ}
    (h : ∀ a ∈ s, Moments l P (F a)) : Moments l P (fun i w => ∑ a ∈ s, F a i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))

end Moments
end Kawasaki.Auxiliary
