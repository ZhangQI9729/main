import Kawasaki.EnergyNormDirection
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth nonincreasing cutoff with a bounded derivative, applied to the running norm. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
namespace Kawasaki.Energy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y v w : E}
  {f g : ℝ → E} {a b c r u : ℝ} {S : Set ℝ}


def localizer (r t : ℝ) := smoothTransition ((2*r-t)/r)

theorem localizer_smooth (r : ℝ) : ContDiff ℝ ∞ (localizer r) :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem localizer_diff (r : ℝ) : Differentiable ℝ (localizer r) :=
  (localizer_smooth r).differentiable (by simp)

theorem localizer_mem (r t : ℝ) : localizer r t ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem localizer_antitone (hr : 0 < r) : Antitone (localizer r) :=
  fun _ _ h => smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_left h _) hr.le)

theorem localizer_one (hr : 0 < r) (ha : a ≤ r) : localizer r a = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ hr).mpr (by linarith))

theorem localizer_zero (hr : 0 < r) (ha : 2*r ≤ a) : localizer r a = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) hr.le)

theorem localizer_flat (hr : 0 < r) (ha : a < r ∨ 2*r < a) : deriv (localizer r) a = 0 := by
  rcases ha with ha|ha
  · have he : localizer r =ᶠ[𝓝 a] (fun _ => 1) :=
      (gt_mem_nhds ha).mono (fun _ h => localizer_one hr (le_of_lt h))
    rw [he.deriv_eq,deriv_const']
  have he : localizer r =ᶠ[𝓝 a] (fun _ => 0) :=
    (lt_mem_nhds ha).mono (fun _ h => localizer_zero hr (le_of_lt h))
  rw [he.deriv_eq,deriv_const']

theorem localizer_bound (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, |deriv (localizer r) s| ≤ K := by
  have hd := (localizer_smooth r).continuous_deriv (by simp)
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := r) (b := 2*r)).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max 1 K,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro s
  by_cases hs : s ∈ Icc r (2*r)
  · exact (hK s hs).trans (le_max_right _ _)
  rw [localizer_flat hr (by simp only [mem_Icc] at hs; grind),abs_zero]
  exact zero_le_one.trans (le_max_left _ _)

def localizerCost (hr : 0 < r) := (localizer_bound hr).choose

theorem localizerCost_pos (hr : 0 < r) : 0 < localizerCost hr :=
  (localizer_bound hr).choose_spec.1

theorem localizer_lipschitz (hr : 0 < r) (a b : ℝ) :
    |localizer r a - localizer r b| ≤ localizerCost hr * |a-b| :=
  convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ => localizer_diff r x)
    (fun x _ => (localizer_bound hr).choose_spec.2 x) (mem_univ b) (mem_univ a)

end Kawasaki.Energy

