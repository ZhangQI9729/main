import Kawasaki.FiniteIto
import Kawasaki.UniformTimes

/-! Left and right limits of finite-jump sums, and identification
of each jump including its possible zero size. -/
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki.JumpSystem.StepPath
variable {S : Type} {w : ℝ → S} (h : StepPath w) {a b t : ℝ}

def beforeSum (a t : ℝ) (F : ℝ → ℝ) := ∑ r ∈ h.jumps a t with r < t, F r

theorem strict_jumps (ht : t ≤ b) :
    {r ∈ h.jumps a b | r < t} = {r ∈ h.jumps a t | r < t} := by
  ext r
  simp only [mem_filter,mem_jumps]
  grind

theorem justBefore_eq (F A : ℝ → ℝ) (ht : t ≤ b) :
    justBefore (h.jumps a b) F A t = h.beforeSum a t F - A t := by
  rw [justBefore,h.strict_jumps ht,beforeSum]

theorem sum_before (a t : ℝ) (F : ℝ → ℝ) :
    h.jumpSum a t F =
      h.beforeSum a t F + if t ∈ h.jumps a t then F t else 0 := by
  have he : {r ∈ h.jumps a t | r < t} = (h.jumps a t).erase t := by
    ext r
    simp only [mem_filter,mem_erase,mem_jumps]
    grind
  rw [jumpSum,beforeSum,he]
  split
  · exact (sum_erase_add _ _ (by assumption)).symm
  · rw [erase_eq_of_notMem (by assumption),add_zero]

theorem right_sum (a t : ℝ) (F : ℝ → ℝ) :
    ∃ u > t, ∀ r, t ≤ r → r < u → h.jumpSum a r F = h.jumpSum a t F := by
  obtain ⟨u,hu,hv⟩ := h.1 t
  refine ⟨u,hu,fun r hr hru => ?_⟩
  apply sum_congr _ (fun _ _ => rfl)
  apply Subset.antisymm _ (h.jumps_subset le_rfl hr)
  intro s hs
  have hm := h.mem_jumps.mp hs
  rcases le_or_gt s t with hst|hts
  · exact h.mem_jumps.mpr ⟨⟨hm.1.1,hst⟩,hm.2⟩
  have hsu := hm.1.2.trans_lt hru
  exact (hm.2 (h.pre_eq hts fun q htq hqs =>
    (hv q htq.le (hqs.trans hsu)).trans (hv s hts.le hsu).symm)).elim

theorem left_sum (a t : ℝ) (F : ℝ → ℝ) :
    ∃ v < t, ∀ r, v < r → r < t → h.jumpSum a r F = h.beforeSum a t F := by
  obtain ⟨v,hv,hz⟩ := h.pre_spec t
  refine ⟨v,hv,fun r hr hrt => ?_⟩
  apply sum_congr _ (fun _ _ => rfl)
  ext s
  rw [mem_filter]
  refine ⟨fun hs => ⟨h.jumps_subset le_rfl hrt.le hs,
    (h.mem_jumps.mp hs).1.2.trans_lt hrt⟩,?_⟩
  rintro ⟨hs,hst⟩
  have hm := h.mem_jumps.mp hs
  rcases le_or_gt s r with hsr|hrs
  · exact h.mem_jumps.mpr ⟨⟨hm.1.1,hsr⟩,hm.2⟩
  have hvs := hr.trans hrs
  exact (hm.2 (h.pre_eq hvs fun q hvq hqs =>
    (hz q hvq (hqs.trans hst)).trans (hz s hvs hst).symm)).elim

theorem jump_ito (y : ℝ → ℝ) {A q φ dφ : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt φ (dφ x) x) (hd : Continuous dφ) (hab : a ≤ b)
    (hA : ACRate A q a b) :
    φ (h.jumpSum a b y - A b) - φ (0-A a) =
      h.jumpSum a b (fun r => φ (h.beforeSum a r y - A r + y r) - φ (h.beforeSum a r y - A r)) -
        ∫ t in Set.Ioc a b, dφ (h.beforeSum a t y - A t) * q t := by
  have he := (finite_ito y hf hd hab hA
    (D := h.jumps a b) (fun _ ht => (h.mem_jumps.mp ht).1)).2
  rw [jumpSum,he,intervalIntegral.integral_of_le hab]
  apply congrArg₂ (· - ·)
  · exact sum_congr rfl fun t ht => by rw [h.justBefore_eq _ _ (h.mem_jumps.mp ht).1.2]
  · exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp only [h.justBefore_eq _ _ ht.2]

end Kawasaki.JumpSystem.StepPath

