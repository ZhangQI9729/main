import Kawasaki.EnergyFourthLimit
import Mathlib.Topology.UniformSpace.Dini

/-! Uniform approximation of the H⁻¹ energy along a compact time interval. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}

def sharpMass (J : ℕ) (p : Phase) := ∑ i ∈ cut J, (p i)^2
def light (ρ : Plane → ℝ) (J : ℕ) (p : Phase) :=
  ∑ i ∈ cut (2*J), filterMode ρ J i*(p i)^2

theorem sharp_le_light (H : Cutoff ρ) (hJ : 0 < J) (p : Phase) :
    sharpMass J p ≤ light ρ J p := by
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (cut_subset (by omega : J ≤ 2*J)) (fun _ _ _ => mul_nonneg (H.nonneg _) (sq_nonneg _)))
  refine Finset.sum_le_sum fun i hi => ?_
  change (p i)^2 ≤ filterMode ρ J i*(p i)^2
  rw [filterMode,H.one (by positivity : 0 < (J:ℝ)) (mem_cut.mp hi),one_mul]

theorem light_le (H : Cutoff ρ) (J : ℕ) (p : Phase) : light ρ J p ≤ ‖p‖^2 := by
  rw [← (phase_square p).tsum_eq]
  exact (Finset.sum_le_sum fun _ _ =>
    mul_le_of_le_one_left (sq_nonneg _) (H.cut_le_one _ _)).trans
      ((phase_square p).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _))

theorem light_limit (H : Cutoff ρ) (p : Phase) :
    Tendsto (fun j => light ρ j p) atTop (𝓝 (‖p‖^2)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' ((phase_square p).comp cut_cofinal) tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun _ hj => sharp_le_light H hj _)
    (Eventually.of_forall fun _ => light_le H _ _)

def massPath (X : Trajectory T) : C(Window T,ℝ) := ⟨_,X.continuous.norm.pow 2⟩
def prefixMass (X : Trajectory T) (J : ℕ) : C(Window T,ℝ) :=
  ⟨fun r => sharpMass J (X r),continuous_finset_sum _ fun i _ =>
    ((phase_eval i).comp X.continuous).pow 2⟩

def massTail (X : Trajectory T) (J : ℕ) := ‖massPath X - prefixMass X J‖

theorem massTail_limit (X : Trajectory T) : Tendsto (massTail X) atTop (𝓝 0) := by
  have hm : Monotone (prefixMass X) :=
    fun _ _ h t => Finset.sum_le_sum_of_subset_of_nonneg (cut_subset h) (fun _ _ _ => sq_nonneg _)
  have hc : Tendsto (prefixMass X) atTop (𝓝 (massPath X)) :=
    ContinuousMap.tendsto_of_monotone_of_pointwise hm (fun r =>
      (phase_square (X r)).comp cut_cofinal)
  simpa only [sub_self,norm_zero] using (hc.const_sub (massPath X)).norm

theorem mass_bound (H : Cutoff ρ) (ht : 0 ≤ T) (X : Trajectory T) (hJ : 0 < J) (s : ℝ) :
    ‖unfoldPath ht X s‖^2 ≤ light ρ J (unfoldPath ht X s) + massTail X J := by
  rw [add_comm,← sub_le_iff_le_add]
  have hi := (massPath X - prefixMass X J).norm_coe_le_norm (DPath.point ht s)
  exact (sub_le_sub_left (sharp_le_light H hJ _) _).trans ((le_abs_self _).trans hi)

end Kawasaki.Energy

