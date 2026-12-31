import Kawasaki.EnergyCausal

/-! Sparse quantization in a bounded ball of the noise space. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
variable {l h u : Window T} {Q : Measure (Noise T)} {w v : Noise T}
    {D E : Type} {F : Noise T → D} {G : Noise T → E} {R K : ℝ}
open Comparison
variable {b₁ b₂ : ℝ → Phase} {v₁ v₂ : Noise T}
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {M D₀ ν A χ : ℝ} {x y z : Phase}
  {G₀ : Chart H M D₀ ν A χ T} {N : Net} {S : Schedule Q σ R l}

theorem sparse_dense : Dense {p | Sparse p} := by
  intro p
  apply mem_closure_of_tendsto (phase_sum p)
  apply Eventually.of_forall
  intro S
  refine ⟨S,fun j hj => ?_⟩
  simp only [lp.coeFn_sum,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => axis_other (fun (he : j = i) => hj (he.symm ▸ hi)) _

def clip (R : ℝ) (x : Phase) := (R/max ‖x‖ R) • x

theorem clip_cont (hR : 0 < R) : Continuous (clip R) :=
  (continuous_const.div (continuous_norm.max continuous_const)
    (fun _ => (hR.trans_le (le_max_right _ _)).ne')).smul continuous_id

theorem clip_eq (hR : 0 < R) (hx : ‖x‖ ≤ R) : clip R x = x := by
  rw [clip,max_eq_right hx,div_self hR.ne',one_smul]

theorem clip_smul (hR : 0 < R) (x : Phase) : max ‖x‖ R • clip R x = R • x := by
  rw [clip,smul_smul,mul_div_cancel₀ _ (hR.trans_le (le_max_right _ _)).ne']

theorem clip_bound (hR : 0 < R) (x : Phase) : ‖clip R x‖ ≤ R := by
  have hm := hR.trans_le (le_max_right ‖x‖ R)
  apply le_of_mul_le_mul_left _ hm
  rw [← Real.norm_of_nonneg hm.le,← norm_smul,clip_smul hR,norm_smul,
    Real.norm_of_nonneg hR.le,Real.norm_of_nonneg hm.le,mul_comm _ R]
  gcongr
  exact le_max_left _ _

theorem clip_lip (hR : 0 < R) (x y : Phase) : ‖clip R x-clip R y‖ ≤ 2 * ‖x-y‖ := by
  let a := max ‖x‖ R
  let b := max ‖y‖ R
  have ha : R ≤ a := le_max_right _ _
  have he : a • (clip R x - clip R y) = R • (x-y) + (b-a) • clip R y := by
    rw [smul_sub,smul_sub,sub_smul,show a • clip R x = _ from clip_smul hR x,
      show b • clip R y = _ from clip_smul hR y]; abel
  have hh : |b-a| ≤ ‖x-y‖ := by
    rw [abs_sub_comm]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le _ _)
  apply le_of_mul_le_mul_left _ (hR.trans_le ha)
  calc
    _ = ‖a • (clip R x-clip R y)‖ := by rw [norm_smul,Real.norm_of_nonneg (hR.le.trans ha)]
    _ ≤ R*‖x-y‖+|b-a| * ‖clip R y‖ := by
      rw [he]
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hR] using
        norm_add_le (R • (x-y)) ((b-a) • clip R y)
    _ ≤ R*‖x-y‖+‖x-y‖*R :=
      add_le_add le_rfl (mul_le_mul hh (clip_bound hR y) (norm_nonneg _) (norm_nonneg _))
    _ ≤ a * (2 * ‖x-y‖) := by nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (x-y))]

end Kawasaki.Energy

