import Kawasaki.EnergyHeatGain
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact integral of the smoothing kernel, including the degenerate time interval. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}

theorem heat_weight_int (ht : 0 ≤ t) :
    Integrable (fun u => (t-u)^(-(3:ℝ)/4)) (timeLaw t) ∧
    (∫ u, (t-u)^(-(3:ℝ)/4) ∂timeLaw t) = 4*t^((1:ℝ)/4) := by
  have he : -1 < -(3:ℝ)/4 := by norm_num
  refine ⟨?_,?_⟩
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    simpa only [sub_self,sub_zero] using
      (intervalIntegral.intervalIntegrable_rpow' (a := t) (b := 0) he).comp_sub_left t
  rw [timeLaw,← intervalIntegral.integral_of_le ht,intervalIntegral.integral_comp_sub_left
    (fun x => x^(-(3:ℝ)/4)) t,sub_self,sub_zero,integral_rpow (Or.inl he),
    show -(3:ℝ)/4+1 = (1:ℝ)/4 by norm_num,Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0)]
  ring

theorem heatControl_pairing (ht : 0 ≤ T) (ν : ℝ) (n : ℕ) (X : Trajectory T) (s : Window T)
    (p : Phase) :
    (∑ i ∈ cut n, (highFactor i*p i)*(highFactor i*heatControl ht ν n X s i)) =
      ∫ r, ∑ i ∈ cut n, (highFactor i*p i)*(highFactor i*relax (ν*rate i^2) s r *
        unfoldPath ht X r i) ∂timeLaw s := by
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [heatControl_mode ht ν hi,← integral_const_mul,← integral_const_mul]
    simp only [mul_assoc]
  intro i _
  exact time_int (continuous_const.mul
    ((continuous_const.mul (relax_cont _ _)).mul ((phase_eval i).comp (unfold_cont ht X)))) _

end Kawasaki.Energy

