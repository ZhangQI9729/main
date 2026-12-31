import Kawasaki.RadiusPrefix

/-! Simultaneous uniform estimates for a pair of smooth approximations of a negative-order distribution. -/
open MeasureTheory Filter Finset Real
open scoped Topology NNReal ComplexConjugate
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {J R s D : ℝ} {N : ℕ}
namespace Cutoff
variable (h : Cutoff ρ)
include h

theorem radius_little (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ J R : ℝ, 1 ≤ J → J ≤ R → R ≤ J+1 → ∀ x : Little h (-s),
      let f r := lowPass ρ r (coeff h (-s) x)
      ‖f J‖ ≤ C * J^s * ‖x‖ ∧ ‖f R‖ ≤ C * J^s * ‖x‖ ∧
      ‖f R - f J‖ ≤ C * J^s * ‖x‖ / √J := by
  obtain ⟨A,ha,he⟩ := h.radius_operator
  let B : ℝ := (4:ℝ)^s/((2:ℝ)^s-1)*(11:ℝ)^s
  have hb : 0 < B := mul_pos (div_pos (by positivity)
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs))) (by positivity)
  let C := max A h.smoothC
  have hc : 0 < C := ha.trans_le (le_max_left _ _)
  refine ⟨C * B,by positivity,fun J R hJ hr ht x => ?_⟩
  let u := coeff h (-s) x
  let g := lowBlocks ρ J u
  have ht' := h.prefix_norm hs hJ x
  have hp (r : ℝ) (hr' : 1 ≤ r) :
      ‖lowPass ρ r (fourierT g)‖ ≤ C * B * J^s * ‖x‖ := by
    have h1 := h.lowPass_norm (by linarith : 0 < r) g
    have h2 := ((Classical.choose_spec h.kernel_L1).2 r hr').trans (le_max_right A h.smoothC)
    exact h1.trans ((mul_le_mul h2 ht' (norm_nonneg _) hc.le).trans_eq (by
      dsimp only [B,C]; ring))
  have hu : 0 < J := by linarith
  dsimp only
  rw [h.radius_prefix (by linarith : J ≤ 2*J),h.radius_prefix (by linarith : R ≤ 2*J)]
  refine ⟨hp J hJ,hp R (hJ.trans hr),(he J R hJ hr ht g).trans ?_⟩
  have hw : A / √J ≤ C / √J := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  exact (mul_le_mul hw ht' (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [B]; ring)

end Cutoff

end Kawasaki

