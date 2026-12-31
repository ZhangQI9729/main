import Kawasaki.RowPotential

/-! The dual of the finite-grid semigroup on the nonconstant modes. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {B D r a : ℝ} {u v : Grid N → ℝ}

def advance (K : Kac (Grid N)) (Q θ : ℝ) (u : Grid N → ℝ) (t : ℝ) :=
  synthesize N (fun j => exp (-(decay K Q θ j*t)) * expandGrid u j)

theorem advance_center (K : Kac (Grid N)) (Q θ : ℝ) (u : Grid N → ℝ) (t : ℝ) :
    ∑ x, advance K Q θ u t x = 0 := synthesize_center _

theorem advance_zero (K : Kac (Grid N)) (Q θ : ℝ) (hu : ∑ x, u x = 0) :
    advance K Q θ u 0 = u := by simp [advance,synthesis hu]

theorem advance_deriv (hk : K.TranslationInvariant) (Q θ : ℝ) (u : Grid N → ℝ) (t : ℝ) :
    HasDerivAt (advance K Q θ u) (relax K Q θ (advance K Q θ u t)) t := by
  let g (s : ℝ) (j : Directions N) := exp (-(decay K Q θ j*s))*expandGrid u j
  have he : HasDerivAt g (-(fun j => decay K Q θ j*g t j)) t := by
    apply hasDerivAt_pi.mpr
    intro j
    simp only [g,Pi.neg_apply]
    convert (((((hasDerivAt_id' t).const_mul (decay K Q θ j)).neg).exp).mul_const
      (expandGrid u j)) using 1
    simp only [Pi.neg_apply]
    ring
  have hv := (synthesize N).hasFDerivAt.comp_hasDerivAt t he
  rw [map_neg,relaxation hk,neg_neg] at hv
  exact hv

theorem advance_cont (hk : K.TranslationInvariant) (Q θ : ℝ) (u : Grid N → ℝ) :
    Continuous (advance K Q θ u) :=
  continuous_iff_continuousAt.mpr fun t => (advance_deriv hk Q θ u t).continuousAt

theorem advance_limit (ha : Stable K Q θ) (u : Grid N → ℝ) :
    Tendsto (advance K Q θ u) atTop (𝓝 0) := by
  rw [← map_zero (synthesize N)]
  apply (synthesize N).continuous.continuousAt.tendsto.comp
    (f := fun t j => exp (-(decay K Q θ j*t))*expandGrid u j)
  refine tendsto_pi_nhds.mpr fun j => ?_
  simpa only [zero_mul,Pi.zero_apply,Function.comp_def] using
    (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop
      (ha.positive j))).mul_const (expandGrid u j)

theorem mass_cont (N : ℕ) : Continuous (mass (N := N)) :=
  continuous_finset_sum _ fun x _ => (continuous_apply x).abs

theorem mass_triangle (u v : Grid N → ℝ) : mass u - mass v ≤ mass (u-v) := by
  unfold mass
  rw [← sum_sub_distrib]
  exact sum_le_sum fun _ _ => abs_sub_abs_le_abs_sub _ _

theorem mass_scale (u : Grid N → ℝ) (ht : 0 ≤ t) : mass (t • u) = t * mass u := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ht,mul_sum]

theorem mass_slope (hk : K.TranslationInvariant) (hQ : 0 < Q) (u : Grid N → ℝ) (a : ℝ)
    (hr : 0 < r) : ∃ᶠ z in 𝓝[>] a, slope (mass ∘ advance K Q 1 u) a z < r := by
  let W := advance K Q 1 u
  let d := relax K Q 1 (W a)
  have he : Tendsto (fun z => mass (slope W a z - d)) (𝓝[>] a) (𝓝 (mass (0 : Grid N → ℝ))) := by
    simpa only [sub_self,Function.comp_def] using ((mass_cont N).tendsto (d-d)).comp
      (((advance_deriv hk Q 1 u a).tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)).sub_const d)
  have ht : Tendsto (fun z => Q*(z-a)) (𝓝[>] a) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (α := ℝ) (x := 𝓝 a))
      (s := Set.Ioi a)).sub_const a).const_mul Q
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,he.eventually (gt_mem_nhds (by simpa [mass] using hr)),
    ht.eventually (ge_mem_nhds one_pos)] with z hz hl hu
  have hp := sub_pos.mpr (Set.mem_Ioi.mp hz)
  have hm : mass (direction (W a) d (z-a)) ≤ mass (W a) := by
    rw [show d = relax K Q 1 (W a) by rfl,relax_step]
    exact lin_mass K _ (mul_pos hQ hp).le hu
  have heq : slope W a z - d = (z-a)⁻¹ • (W z - direction (W a) d (z-a)) := by
    rw [slope_def_module,direction,← sub_sub,smul_sub _ (W z - W a),inv_smul_smul₀ hp.ne']
  rw [heq,mass_scale _ (inv_nonneg.mpr hp.le)] at hl
  rw [slope_def_field,Function.comp_apply,Function.comp_apply,div_eq_inv_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((sub_le_sub_left hm (mass (W z))).trans
    (mass_triangle _ _)) (inv_nonneg.mpr hp.le)) hl

theorem advance_mass (hk : K.TranslationInvariant) (hQ : 0 < Q) (hu : ∑ x, u x = 0)
    (ht : 0 ≤ t) : mass (advance K Q 1 u t) ≤ mass u := by
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    ((mass_cont N).comp (advance_cont hk Q 1 u)).continuousOn (B := fun _ => mass u)
    (B' := fun _ => 0) ?_ continuousOn_const (fun x _ =>
      (hasDerivAt_const x _).hasDerivWithinAt) (fun x _ _ => mass_slope hk hQ u x)
    (Set.right_mem_Icc.mpr ht)
  simp [advance_zero K Q 1 hu]

end Kawasaki.Auxiliary
