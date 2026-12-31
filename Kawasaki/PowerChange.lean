import Kawasaki.PowerTranslation

/-! Each term in a Wick increment has at least one factor of the underlying increment. The counterterms cancel exactly. -/
open MeasureTheory Filter Finset
open scoped Topology ContDiff ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki
namespace Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a γ s t C D : ℝ}
    {u z : Spectrum} {f g : C(Torus,ℂ)} {m J : ℕ}
variable {b : Bool}
open Chaos

theorem product_bound (H : Cutoff ρ) (r : ProductRule γ s C)
    (v : Little H γ) (w : Little H s) (j : ℕ) :
    ‖regularProduct r H v w j‖ ≤ (2*H.smoothC*C)^j * ‖v‖^j * ‖w‖ := by
  have := H.smoothC_pos
  have := r.pos
  induction j with
  | zero => simp [regularProduct]
  | succ j ih =>
    rw [regularProduct]
    apply (r.multiply_bound H v _).trans
    apply (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 2*H.smoothC*C*‖v‖)).trans_eq
    rw [pow_succ,pow_succ]
    ring

def changeConstant (H : Cutoff ρ) (C : ℝ) (m i : ℕ) :=
  (m.choose i : ℝ) * (2*H.smoothC*C)^(m-i)

theorem change_nn (H : Cutoff ρ) (r : ProductRule γ s C) (m i : ℕ) :
    0 ≤ changeConstant H C m i := by
  have := H.smoothC_pos
  have := r.pos
  unfold changeConstant
  positivity

theorem power_change (H : Cutoff ρ) (r : ProductRule γ s C) (D : ℝ) (m : ℕ)
    (hu : RealSpectrum u) (hz : RealSpectrum z) (b : Bool) (J : ℝ) :
    ‖Chaos.powerAt H s D m b J u - Chaos.powerAt H s D m b J z‖ ≤
      ∑ i ∈ range m, changeConstant H C m i *
        (‖Chaos.powerAt H γ D 1 b J u - Chaos.powerAt H γ D 1 b J z‖^(m-i) *
          ‖Chaos.powerAt H s D i b J z‖) := by
  have hh : RealSpectrum (u-z) := by
    intro k
    rw [Pi.sub_apply,Pi.sub_apply,hu,hz,map_sub]
  have he : Chaos.powerAt H γ D 1 b J (u-z) =
      Chaos.powerAt H γ D 1 b J u - Chaos.powerAt H γ D 1 b J z := by
    apply coeff_injective H γ
    rw [coeff_sub,powerAt_coeff,powerAt_coeff,powerAt_coeff,polynomialAt,polynomialAt,polynomialAt,
      hermiteT,hermiteT,hermiteT,eq_sub_iff_add_eq,← Comparison.fourier_add,← projected_add,
      sub_add_cancel]
  have ht := power_shift H r D m hh hz b J
  rw [sub_add_cancel,translate,sum_range_succ,Nat.choose_self,one_smul,tsub_self,
    regularProduct,he] at ht
  rw [ht,add_sub_cancel_right]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  apply norm_nsmul_le.trans
  rw [changeConstant,mul_assoc (m.choose i : ℝ),← mul_assoc ((2*H.smoothC*C)^(m-i))]
  exact mul_le_mul_of_nonneg_left (product_bound H r _ _ _) (Nat.cast_nonneg _)

end Wick

end Kawasaki

