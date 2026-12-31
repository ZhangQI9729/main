import Kawasaki.LevyVector
import Kawasaki.Skorokhod

/-! Appending an increment to the values observed at a finite
set of times. The empty past is based at the deterministic value 0. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W}
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
namespace BrownianTimes
variable {ι : Type} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}

def last (S : Finset (Window T)) : ℝ := if h : S.Nonempty then (S.max' h).val else 0

def previous (S : Finset (Window T)) (x : S → ℝ) : ℝ :=
  if h : S.Nonempty then x ⟨S.max' h,S.max'_mem h⟩ else 0

theorem last_le {t : Window T} {S : Finset (Window T)} (ht : ∀ r ∈ S, r < t) :
    0 ≤ last S ∧ last S ≤ t.val := by
  unfold last
  split
  · exact ⟨(S.max' _).property.1,(ht _ (S.max'_mem _)).le⟩
  · exact ⟨le_rfl,t.property.1⟩

theorem le_last {S : Finset (Window T)} (r : S) : r.val.val ≤ last S := by
  rw [last,dif_pos (show S.Nonempty from ⟨r.val,r.property⟩)]
  exact S.le_max' _ r.property

def append (S : Finset (Window T)) (t : Window T) (z : (S → ℝ) × ℝ)
    (r : ↥(insert t S)) : ℝ :=
  if h : r.val ∈ S then z.1 ⟨r.val,h⟩ else previous S z.1 + z.2

theorem measurable_append (S : Finset (Window T)) (t : Window T) :
    Measurable (append S t) := by
  apply measurable_pi_lambda
  intro r
  unfold append previous
  split
  · exact (measurable_pi_apply _).comp measurable_fst
  · split
    · exact ((measurable_pi_apply _).comp measurable_fst).add measurable_snd
    · exact measurable_const.add measurable_snd

def observations (S : Finset (Window T)) (B : ι → ℝ → W → ℝ) (w : W) (i : ι) (r : S) :=
  B i r.val.val w

theorem measurable (h : DiagonalBracket P 𝓕 T B v) (S : Finset (Window T)) :
    Measurable[𝓕 (last S)] (observations S B) := by
  have hu (i : ι) (r : S) := (h.diag i).left.mart.adapted r.val.property (le_last r)
  letI : MeasurableSpace W := 𝓕 (last S)
  exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun r => hu i r

theorem previous_eq (h : DiagonalBracket P 𝓕 T B v) (S : Finset (Window T)) (w : W) (i : ι) :
    previous S (observations S B w i) = B i (last S) w := by
  by_cases hs : S.Nonempty
  · rw [previous,last,dif_pos hs,dif_pos hs]; rfl
  · rw [previous,last,dif_neg hs,dif_neg hs,(h.diag i).left.zero]; rfl

theorem append_eq (h : DiagonalBracket P 𝓕 T B v) (S : Finset (Window T)) (t : Window T) :
    (fun w i => append S t (observations S B w i,jointInc B (last S) t.val w i)) =
      observations (insert t S) B := by
  funext w i r
  unfold append
  simp only
  split
  · rfl
  · rename_i hr
    have he := (Finset.mem_insert.mp r.property).resolve_right hr
    rw [previous_eq h]
    simp [observations,he,jointInc,inc]

end BrownianTimes
end Kawasaki
