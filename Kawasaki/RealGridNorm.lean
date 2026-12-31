import Kawasaki.NoiseControl
import Kawasaki.GridRestriction
import Kawasaki.GridMultiplication
import Kawasaki.ExtGrid

/-! Real-valued form of the grid Besov estimates. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Chaos
variable {N j : ℕ} {ρ : Plane → ℝ} {s t : ℝ} {f g : Grid N → ℝ}

def cx (f : Grid N → ℝ) (x : Grid N) := (f x:ℂ)

def gn (ρ : Plane → ℝ) (s : ℝ) (f : Grid N → ℝ) := gridNorm ρ s (cx f)

theorem gn_pos (ρ : Plane → ℝ) (s : ℝ) (f : Grid N → ℝ) : 0 ≤ gn ρ s f :=
  gridNorm_nonneg _ _ _

theorem gn_add (ρ : Plane → ℝ) (s : ℝ) (f g : Grid N → ℝ) :
    gn ρ s (f+g) ≤ gn ρ s f + gn ρ s g := by
  apply gridNorm_le.mpr
  intro j hj
  have he : gridBlock ρ j (cx (f+g)) = gridBlock ρ j (cx f) + gridBlock ρ j (cx g) := by
    funext x
    simp only [gridBlock,gridOp_conv,convGrid,cx,Pi.add_apply,Complex.ofReal_add,
      mul_add,sum_add_distrib]
  rw [he]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Kawasaki.weight_pos s j).le).trans
  rw [mul_add]
  exact add_le_add (gridNorm_bound _ _ _ hj) (gridNorm_bound _ _ _ hj)

theorem gn_scale (ρ : Plane → ℝ) (s t : ℝ) (f : Grid N → ℝ) :
    gn ρ s (fun x => t*f x) ≤ |t| * gn ρ s f := by
  apply gridNorm_le.mpr
  intro j hj
  have he : gridBlock ρ j (cx (fun x => t*f x)) = (t:ℂ) • gridBlock ρ j (cx f) := by
    funext x
    simp only [gridBlock,gridOp_conv,convGrid,cx,Complex.ofReal_mul,Pi.smul_apply,
      smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gridNorm_bound _ _ _ hj) (abs_nonneg _)

theorem gn_sub (ρ : Plane → ℝ) (s : ℝ) (f g : Grid N → ℝ) :
    gn ρ s (f-g) ≤ gn ρ s f + gn ρ s g := by
  rw [sub_eq_add_neg]
  apply (gn_add _ _ _ _).trans
  exact add_le_add le_rfl (by simpa using gn_scale ρ s (-1) g)

theorem gn_one (H : Cutoff ρ) (s : ℝ) (N : ℕ) : gn ρ s (1 : Grid N → ℝ) ≤ 1 := by
  apply gridNorm_le.mpr
  intro j _
  have he : cx (1 : Grid N → ℝ) = mode 0 := by funext x; simp [cx]
  have ht (x : Grid N) : gridBlock ρ j (cx (1 : Grid N → ℝ)) x = gridBand ρ N j 0 := by
    rw [he]; simp [gridBlock,gridOp,dft_mode]
  have hu : gridBlock ρ j (cx (1 : Grid N → ℝ)) = fun _ => (gridBand ρ N j 0:ℂ) := funext ht
  rw [hu]
  cases j with
  | zero =>
    have hv : gridBand ρ N 0 0 = 1 := by
      rw [gridBand,if_pos (Nat.zero_le _),band]; exact H.one one_pos (by simp)
    rw [hv,Complex.ofReal_one,dyadicWeight,pow_zero,one_mul]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => le_of_eq norm_one)
  | succ n =>
    have hv := H.grid_zero N (Nat.succ_pos n)
    rw [stencil_sum] at hv
    rw [hv,show (fun _ : Grid N => (0:ℂ)) = 0 from rfl,norm_zero,mul_zero]
    exact zero_le_one

theorem gn_ext (H : Cutoff ρ) (s : ℝ) (f : Grid N → ℝ) :
    gn ρ s f ≤ 6 * 64^|s| * ‖extendField H s f‖ := by
  apply H.grid_restrict_ext
  have he := (little_norm_le H s (norm_nonneg (extendField H s f))).mp le_rfl
  rw [extendField_fourier] at he
  exact he

theorem ext_gn (H : Cutoff ρ) (hs : 0 < s) :
    ∃ A, 0 < A ∧ ∀ N, 16 ≤ N → ∀ f : Grid N → ℝ,
      ‖extendField H (-s) f‖ ≤ A * gn ρ (-(s/2)) f := by
  obtain ⟨A,hA,he⟩ := H.grid_interpolate (-(s/2)) (half_pos hs)
  refine ⟨A,hA,fun N hN f => ?_⟩
  apply (little_norm_le H _ (mul_nonneg hA.le (gn_pos _ _ _))).mpr
  rw [extendField_fourier]
  have hu := he N hN (cx f)
  rw [show -(s/2)-s/2 = -s by ring] at hu
  exact hu

end Kawasaki.Auxiliary
