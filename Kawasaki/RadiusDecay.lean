import Kawasaki.RadiusPeak

/-! Interpolate the improved maximum with rapid off-diagonal decay to gain a factor J⁻¹ᐟ². -/
open MeasureTheory Filter Finset Real
open scoped Topology NNReal ComplexConjugate
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {J R s D : ℝ} {N : ℕ}
namespace Cutoff
variable (h : Cutoff ρ)
include h

theorem radius_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ J R : ℝ, 1 ≤ J → J ≤ R → R ≤ J+1 → ∀ v,
      ‖smoothKernel ρ R v - smoothKernel ρ J v‖ ≤
        C / √J * (J^2/(1+J*‖v‖)^3) := by
  obtain ⟨A,ha,he⟩ := h.radius_peak
  obtain ⟨B,hb,hd⟩ := h.kernel_decay 6
  refine ⟨√(A*(5*B)),by positivity,fun J R hJ hr ht v => ?_⟩
  have hj : 0 < J := by linarith
  have hR := hj.trans_le hr
  have hc : ‖smoothKernel ρ R v - smoothKernel ρ J v‖ ≤ 5*B*J^2/(1+J*‖v‖)^6 := by
    refine (norm_sub_le _ _).trans ((add_le_add (hd R (hJ.trans hr) v) (hd J hJ v)).trans ?_)
    calc
      _ ≤ B*(2*J)^2/(1+J*‖v‖)^6 + B*J^2/(1+J*‖v‖)^6 := by gcongr; linarith
      _ = _ := by ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq]
  apply (mul_le_mul (he J R hJ hr ht v) hc (norm_nonneg _) (by positivity)).trans
  apply le_of_eq
  rw [mul_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hj.le]
  field_simp

theorem radius_L1 :
    ∃ C : ℝ, 0 < C ∧ ∀ J R : ℝ, 1 ≤ J → J ≤ R → R ≤ J+1 →
      (∫ v, ‖smoothKernel ρ R v - smoothKernel ρ J v‖ ∂haarTorus) ≤ C / √J := by
  obtain ⟨A,ha,he⟩ := h.radius_decay
  refine ⟨A*264,by positivity,fun J R hJ hr ht => ?_⟩
  have hj : 0 < J := by linarith
  obtain ⟨N,hN⟩ := ((mesh_tendsto.const_mul J).eventually
    (gt_mem_nhds (by simp : J * 0 < (1:ℝ)))).exists
  let f (v : Torus) := ‖smoothKernel ρ R v - smoothKernel ρ J v‖
  have hf : Continuous f := ((h.kernel_cont (hj.trans_le hr)).sub (h.kernel_cont hj)).norm
  have hi (y : Grid N) : Integrable (fun v => f (v-gridPoint y)) haarTorus :=
    (hf.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb (v : Torus) : mesh N^2 * ∑ y : Grid N, f (v-gridPoint y) ≤ A*264 / √J := by
    apply (mul_le_mul_of_nonneg_left (sum_le_sum fun y (_ : y ∈ (univ : Finset (Grid N))) =>
      he J R hJ hr ht (v-gridPoint y)) (sq_nonneg _)).trans
    rw [← mul_sum,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (decay_shifted_grid hj hN.le v)
      (by positivity : 0 ≤ A/√J)).trans_eq (by ring)
  have hu := integral_mono ((integrable_finset_sum _ (fun i _ => hi i)).const_mul (mesh N ^ 2))
    (integrable_const _) hb
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => hi i)] at hu
  simp only [integral_sub_right_eq_self f, sum_const, card_univ,
    nsmul_eq_mul, mesh_card, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (mesh_pos N).ne'),
    one_mul,integral_const,probReal_univ,one_smul] at hu
  exact hu

end Cutoff

end Kawasaki

