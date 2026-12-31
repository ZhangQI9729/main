import Kawasaki.ScalarCompensation

/-! Mark the observed state transitions by a finite set I.
Silent transitions produce no atom. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {a u b : ℝ}

abbrev Marked (Ω I : Type) := ℝ → Ω → I → ℝ

def PredictableMark (𝓕 : Filtration ℝ m) (a : ℝ) (F : Marked Ω I) :=
  ∀ i, Pred 𝓕 a (fun t w => F t w i)

def MarkEnvelope (μ : Measure Ω) (u b : ℝ) (F : Marked Ω I) :=
  ∀ i, Envelope μ u b (fun t w => F t w i)

def MarkBound (F : Marked Ω I) (C : ℝ) := ∀ t w i, |F t w i| ≤ C

omit [Fintype I] in
theorem MarkBound.envelope [IsFiniteMeasure μ] {F : Marked Ω I} {C : ℝ} (hf : MarkBound F C) :
    MarkEnvelope μ u b F := fun _ => Envelope.of_bound (fun _ _ _ => hf _ _ _)

omit [Fintype I] in
theorem MarkEnvelope.restrict {F : Marked Ω I} (he : MarkEnvelope μ a b F) (hau : a ≤ u) :
    MarkEnvelope μ u b F := fun i => (he i).restrict hau

variable (label : S → S → I)

open scoped Classical in
def tag (i : I) (x y : S) : ℝ := if x ≠ y ∧ label x y = i then 1 else 0

omit [Fintype I] [Fintype S] in
theorem tag_nonneg (i : I) (x y : S) : 0 ≤ tag label i x y := by unfold tag; split <;> norm_num

omit [Fintype I] [Fintype S] in
theorem tag_self (i : I) (x : S) : tag label i x x = 0 := by simp [tag]

omit [Fintype S] in
theorem tag_sum {x y : S} (hxy : x ≠ y) (v : I → ℝ) :
    ∑ i, tag label i x y * v i = v (label x y) := by
  classical
  simp [tag,hxy,ite_mul]

def intensity (J : JumpSystem S B) (label : S → S → I) (x : S) (i : I) :=
  J.diagonal (tag label i) x

omit [Fintype I] in
theorem intensity_nonneg (J : JumpSystem S B) (x : S) (i : I) : 0 ≤ J.intensity label x i :=
  J.diagonal_nonneg (tag_nonneg label i) (tag_self _ _) x

def charge (J : JumpSystem S B) (label : S → S → I) (x : S) (v : I → ℝ) :=
  ∑ i, J.intensity label x i * v i

open scoped Classical in
theorem charge_eq (J : JumpSystem S B) (x : S) (v : I → ℝ) :
    J.charge label x v =
    ∑ z, J.rate x z * (if x = J.dest x z then 0 else v (label x (J.dest x z))) := by
  simp only [charge,intensity,diagonal_eq J _ (tag_self label _),sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← mul_sum]
  by_cases he : x = J.dest x z
  · rw [if_pos he,← he]
    simp [tag_self]
  rw [if_neg he,tag_sum _ he]

theorem intensity_sum (J : JumpSystem S B) (x : S) :
    (∑ i, J.intensity label x i) ≤ J.ceiling := by
  have he := charge_eq label J x (fun _ => 1)
  simp only [charge,mul_one] at he
  rw [he]
  exact le_trans (sum_le_sum fun z _ => mul_le_of_le_one_right (J.nonneg x z)
    (by split <;> norm_num)) (J.rate_sum x)

theorem charge_bound (J : JumpSystem S B) (x : S) {v : I → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (hv : ∀ i, |v i| ≤ C) : |J.charge label x v| ≤ J.ceiling*C := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (intensity_sum label J x) hc)
  rw [sum_mul]
  exact sum_le_sum fun i _ => by
    rw [abs_mul,abs_of_nonneg (intensity_nonneg label J x i)]
    exact mul_le_mul_of_nonneg_left (hv i) (intensity_nonneg label J x i)

def compensating (J : JumpSystem S B) (X : ℝ → Ω → S) (label : S → S → I)
    (F : Marked Ω I) (u b : ℝ) (w : Ω) :=
  ∫ t in Set.Ioc u b, J.charge label (X t w) (F t w)

namespace Chain
variable (h : Chain ℓ μ X)

def jumping (label : S → S → I) (F : Marked Ω I) (u b : ℝ) (w : Ω) :=
  (h.regular w).jumpSum u b (fun t => F t w (label (h.leftState t w) (X t w)))

def compensated (label : S → S → I) (F : Marked Ω I) (u b : ℝ) (w : Ω) :=
  h.jumping label F u b w - J.compensating X label F u b w

theorem jumping_eq (F : Marked Ω I) (w : Ω) :
    h.jumping label F u b w =
    ∑ i, h.scalarJumps (tag label i) (fun t v => F t v i) u b w := by
  unfold jumping scalarJumps StepPath.jumpSum
  rw [sum_comm (s := univ)]
  exact sum_congr rfl fun t ht => (tag_sum label ((h.regular w).mem_jumps.mp ht).2 (F t w)).symm

end Chain
end Kawasaki.JumpSystem

