import Kawasaki.EnergyVolterraEstimate
import Mathlib.Topology.MetricSpace.Contracting

/-! Invertibility of the pathwise variational equation for the finite-dimensional evolution. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}

theorem primitive_injective (ht : 0 ≤ T) (hK : 0 ≤ K)
    (hh : ∀ t, ‖Z t - V t‖ ≤ K * ‖X t - Y t‖)
    (he : X - timePrimitive ht Z = Y - timePrimitive ht V) : X = Y := by
  have h : X-Y = timePrimitive ht (Z-V) := by
    rw [map_sub]
    linear_combination (norm := abel) he
  let b := 2*K+1
  have hb : 0 < b := by unfold b; positivity
  have hu : ‖rescalePath (-b) (X-Y)‖ ≤ (1/2)*‖rescalePath (-b) (X-Y)‖ := by
    conv_lhs => rw [h]
    apply weighted_primitive ht hK hb (by unfold b; linarith)
    intro t
    have h' := (rescalePath (-b) (X-Y)).norm_coe_le_norm t
    rw [rescale_norm,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),ContinuousMap.sub_apply] at h'
    rw [mul_assoc]
    exact (hh t).trans (mul_le_mul_of_nonneg_left h' hK)
  have hz : rescalePath (-b) (X-Y) = 0 := norm_eq_zero.mp
    (le_antisymm (by linarith) (norm_nonneg _))
  have h' := rescale_cancel (-b) (X-Y)
  rw [hz] at h'
  exact sub_eq_zero.mp (h'.symm.trans (ContinuousMap.ext fun _ => smul_zero _))

theorem primitive_bijective (ht : 0 ≤ T) (R : Trajectory T →L[ℝ] Trajectory T)
    (hK : 0 ≤ K) (hR : ∀ X t, ‖R X t‖ ≤ K * ‖X t‖) :
    Function.Bijective (ContinuousLinearMap.id ℝ (Trajectory T) - (timePrimitive ht).comp R) := by
  constructor
  · intro X Y he
    refine primitive_injective ht hK (Z := R X) (V := R Y) ?_ he
    intro t
    simpa only [map_sub,ContinuousMap.sub_apply] using hR (X-Y) t
  intro V
  let b := 2*K+1
  have hb : 0 < b := by unfold b; positivity
  let f (X : Trajectory T) := rescalePath (-b) (V + timePrimitive ht (R (rescalePath b X)))
  have hf : ContractingWith (1/2) f := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
    rw [dist_eq_norm,dist_eq_norm]
    simp only [f,← rescale_sub,add_sub_add_left_eq_sub,← map_sub,NNReal.coe_div,
      NNReal.coe_one,NNReal.coe_ofNat]
    apply weighted_primitive ht hK hb (by unfold b; linarith)
    intro t
    refine (hR _ _).trans ?_
    rw [rescale_norm,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((X-Y).norm_coe_le_norm t) (exp_pos _).le) hK
  let X := hf.fixedPoint f
  have he : f X = X := hf.fixedPoint_isFixedPt
  have he' := congrArg (rescalePath (- -b)) he
  unfold f at he'
  rw [rescale_cancel,neg_neg] at he'
  exact ⟨rescalePath b X,sub_eq_iff_eq_add.mpr he'.symm⟩

end Kawasaki.Energy

