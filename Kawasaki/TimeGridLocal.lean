import Kawasaki.TimeGridModification

/-! Translate the continuous modification from a positive time window to an arbitrary bounded real interval. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.TimeGrid
variable {T : ℝ} {K j n i p : ℕ} {E : Type} [NormedAddCommGroup E]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Window T → Ω → E}
  {hT : 0 < T} {A B : ℝ}
open TopologicalSpace
variable {U : ℝ → Ω → ℝ} {V : ℕ → ℝ → Ω → ℝ}

def radius (n : ℕ) := (n:ℝ)+1
def centered (n : ℕ) := Set.Ioo (-(radius n)) (radius n)

theorem centered_zero (n : ℕ) : 0 ∈ centered n := by
  have he : 0 < radius n := by unfold radius; positivity
  exact ⟨neg_neg_of_pos he,he⟩

theorem covers (t : ℝ) : ∃ n : ℕ, t ∈ centered n := by
  obtain ⟨n,hn⟩ := exists_nat_gt |t|
  refine ⟨n,?_⟩
  exact abs_lt.mp (hn.trans (by unfold radius; linarith))

theorem translated [IsProbabilityMeasure P] (hp : 3 ≤ p) (hB : 0 ≤ B)
    (hm : ∀ t, Measurable (U t)) (hi : ∀ t, AllLp P (U t))
    (he : ∀ r t, r ≤ t → (∫ w, ‖U t w-U r w‖^(2*p) ∂P) ≤ B*(t-r)^p) (n : ℕ) :
    ∃ Y : ℝ → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ w, Continuous fun t => Y t w) ∧
      ∀ t ∈ centered n, Y t =ᵐ[P] U t := by
  let R := radius n
  have hR : 0 < 2*R := by unfold R radius; positivity
  let X (t : Window (2*R)) := U (t.val-R)
  have h : Control P X p B := by
    refine ⟨hp,hB,fun s t hst => ⟨norm_int ((hi _).sub (hi _)) _,?_⟩⟩
    simpa only [sub_sub_sub_cancel_right] using he _ _ (show s.val-R ≤ t.val-R by linarith)
  obtain ⟨Y,hY,hf⟩ := h.modification hR fun _ => hm _
  let z t := DPath.point hR.le (t+R)
  have hz : Continuous z := (DPath.point_cont hR.le).comp (continuous_id.add continuous_const)
  refine ⟨fun t w => Y w (z t),fun t =>
    ((continuous_eval_const (z t)).comp_stronglyMeasurable hY).measurable,
    fun w => (Y w).continuous.comp hz,fun t ht => ?_⟩
  have ht' : -R < t ∧ t < R := ht
  have hv : (z t).val - R = t := by
    change min (max 0 (t+R)) (2*R) - R = t
    rw [max_eq_right (by linarith),min_eq_left (by linarith),add_sub_cancel_right]
  simpa only [X,hv] using hf (z t)

end Kawasaki.TimeGrid

