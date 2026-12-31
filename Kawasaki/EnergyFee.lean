import Kawasaki.EnergyNested

/-! Continuous finite-dimensional energy on phase space. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}

def fee (ρ : Plane → ℝ) (ν χ : ℝ) (J : ℕ) (p : Phase) :=
  ν*gradAt ρ J p + χ/2*fourthAt ρ J p

def multiplier (H : Cutoff ρ) := 1+H.smoothC^4
theorem multiplier_pos (H : Cutoff ρ) : 0 < multiplier H := by unfold multiplier; positivity

theorem fee_nn (ρ : Plane → ℝ) (hn : 0 < ν) (hc : 0 ≤ χ) (J : ℕ) (p : Phase) :
    0 ≤ fee ρ ν χ J p :=
  add_nonneg (mul_nonneg hn.le (grad_nn _ _)) (mul_nonneg (by positivity) (sq_nonneg _))

theorem fee_nested (H : Cutoff ρ) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hJ : 0 < J) (h : 2*J ≤ n) (p : Phase) :
    fee ρ ν χ J p ≤ multiplier H * fee ρ ν χ n p := by
  have hg := mul_le_mul_of_nonneg_left (grad_nested H hJ h p) hn.le
  have hf := mul_le_mul_of_nonneg_left (fourth_nested H hJ h p) (show 0 ≤ χ/2 by positivity)
  have hp : 0 ≤ gradAt ρ n p := grad_nn _ _
  have hq : 0 ≤ fourthAt ρ n p := sq_nonneg _
  unfold fee multiplier
  linarith [show 0 ≤ H.smoothC^4*(ν*gradAt ρ n p) by positivity,
    show 0 ≤ χ/2*fourthAt ρ n p by positivity]

theorem fee_loc (ν χ : ℝ) (J : ℕ) (x : Rough H) :
    fee ρ ν χ J (loc x) = payment ν χ J x := by
  have he : row ρ J (spectrum 0 (loc x)) = project J x := by
    funext i
    rw [row,spectrum_read,project_eq,loc_mode]
    rfl
  simp only [fee,gradAt,fourthAt,slice,he]; rfl

theorem row_cont (ρ : Plane → ℝ) (J : ℕ) (M : ℝ) (i : RealMode) :
    Continuous (fun p : Phase => row ρ J (spectrum M p) i) := by
  simp only [row,spectrum_read,amplitudes]
  exact continuous_const.mul (continuous_const.mul (phase_eval i))

theorem gradAt_cont (ρ : Plane → ℝ) (J : ℕ) : Continuous (gradAt ρ J) :=
  continuous_finset_sum _ fun i _ => continuous_const.mul ((row_cont ρ J 0 i).pow 2)

theorem slice_cont (ρ : Plane → ℝ) (J : ℕ) (s : Grid (quadN J)) :
    Continuous (fun p => slice ρ J p s) :=
  continuous_finset_sum _ fun i _ => (row_cont ρ J 0 i).mul continuous_const

theorem fourthAt_cont (ρ : Plane → ℝ) (J : ℕ) : Continuous (fourthAt ρ J) := by
  have he := slice_cont ρ J
  unfold fourthAt
  simp only [two_sq,dot,gridPair,Pi.mul_apply]
  exact continuous_const.mul (continuous_finset_sum _ fun i _ =>
    ((he i).mul (he i)).mul ((he i).mul (he i)))

theorem fee_cont (ρ : Plane → ℝ) (ν χ : ℝ) (J : ℕ) : Continuous (fee ρ ν χ J) :=
  (continuous_const.mul (gradAt_cont ρ J)).add (continuous_const.mul (fourthAt_cont ρ J))

end Kawasaki.Energy

