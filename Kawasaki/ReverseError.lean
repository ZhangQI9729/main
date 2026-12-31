import Kawasaki.CylinderTaylor
import Kawasaki.GaussianRecurrence
import Kawasaki.LevyGaussian
import Kawasaki.VanishingWeight

/-! Gaussian fourth moments and the expected absolute Taylor error
against one further martingale component. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
variable {W E ι : Type} [m : MeasurableSpace W] [MeasurableSpace E] [TopologicalSpace E]
    {P : Measure W} [IsProbabilityMeasure P]
    {Y : ℝ → W → E} {b F x : E → ℝ} {t K : ℝ}
variable {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {c d : ℝ}
variable {b' x' : E → ℝ}

open ProbabilityTheory
namespace Coordinate
variable (h : Coordinate P 𝓕 Y x b M c)
include h

theorem normal (ht : t ∈ Icc (0:ℝ) 1) :
    MeasurePreserving (M t) P (Quadratic.law (t*c)) := by
  have hg := h.bracket.gaussian le_rfl ht.1 ht.2
  rw [show inc M 0 t = M t by funext w; simp [inc,h.bracket.left.zero],sub_zero] at hg
  exact ⟨hg.meas,hg.law⟩

theorem fourth (ht : t ∈ Icc (0:ℝ) 1) :
    MemLp (fun w => (M t w)^2) 2 P ∧
      (∫ w, ((M t w)^2)^2 ∂P) ≤ (4*t*c)^2 := by
  have hh : AllLp P (M t) := fun p hp =>
    (memLp_id_gaussianReal' p hp).comp_measurePreserving (h.normal ht)
  refine ⟨(show MemLp (fun w => M t w ^ 2) 2 P by simp_rw [sq]; exact hh.mul hh 2 (by norm_num)),?_⟩
  have he := Chaos.gauss_moment (h.normal ht)
    (mul_nonneg ht.1 (h.bracket.nonneg zero_lt_one)) 2
  norm_num at he
  simp only [← pow_mul,show 2*2=4 by decide]
  convert he using 2
  ring

def item (Y : ℝ → W → E) (b : E → ℝ) (M L : ℝ → W → ℝ) (t : ℝ) (w : W) :=
  (t*|average Y b t w| + (M t w)^2)*|L t w|

def cost (μ : Measure E) (b : E → ℝ) (c : ℝ) := √(∫ u, b u ^ 2 ∂μ) + 4*c

theorem item_bound (hl : Coordinate P 𝓕 Y x' b' L d) (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (item Y b M L t) P ∧
      (∫ w, item Y b M L t w ∂P) ≤ t * cost (P.map (Y 0)) b c * √(t*d) := by
  obtain ⟨ha,ha'⟩ := h.motion.avg_second h.drift h.second ht.1
  obtain ⟨hm,hm'⟩ := h.fourth ht
  have hi := hl.bracket.left.lp ht
  have hj : Integrable (fun w => |average Y b t w| * |L t w|) P :=
    ha.abs.integrable_mul hi.abs
  have hk : Integrable (fun w => (M t w)^2 * |L t w|) P :=
    hm.integrable_mul hi.abs
  have he := real_cauchy ha hi
  have he' := real_cauchy hm hi
  have hc := h.bracket.nonneg zero_lt_one
  have ht0 := ht.1
  rw [hl.bracket.second ht] at he he'
  simp only [abs_of_nonneg (sq_nonneg (_:ℝ))] at he'
  unfold item
  simp only [add_mul,mul_assoc]
  refine ⟨(hj.const_mul _).add hk,?_⟩
  rw [integral_add (hj.const_mul _) hk,integral_const_mul,cost]
  have hg : √(∫ w, ((M t w)^2)^2 ∂P) ≤ 4*t*c :=
    (sqrt_le_sqrt hm').trans_eq (sqrt_sq (by positivity))
  calc
    _ ≤ t * (√(∫ u, b u ^ 2 ∂P.map (Y 0)) * √(t*d)) + 4*t*c*√(t*d) := by
      apply add_le_add (mul_le_mul_of_nonneg_left (he.trans
        (mul_le_mul_of_nonneg_right (sqrt_le_sqrt ha') (by positivity))) ht.1)
      exact he'.trans (mul_le_mul_of_nonneg_right hg (by positivity))
    _ = _ := by ring

end Coordinate
end Kawasaki.Reversal
