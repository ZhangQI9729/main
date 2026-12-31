import Kawasaki.FourierOrder
import Kawasaki.DistributionExpansion

/-! Finite order bounds and complex linearity of the Fourier model of distributions. -/
open MeasureTheory Filter Real UnitAddTorus
open scoped Topology ContDiff Real
noncomputable section
namespace Kawasaki.TorusDist
variable {u : Spectrum} {f : C(Torus,ℂ)} {k : Frequency} {m : ℕ}

theorem action_bound (w : TorusDist) {n : ℕ} (h : w.modes ∈ modeBox n) (φ : Test) :
    ‖w.action φ‖ ≤ n * seminorm φ (n+3) * ∑' k : Frequency, 1/(1+freqLen k)^3 := by
  have ht := (w.summable φ).norm
  apply (norm_tsum_le_tsum_norm ht).trans
  rw [← tsum_mul_left]
  apply ht.tsum_le_tsum _ (summable_plane_decay.mul_left _)
  intro k
  have hk := freqLen_nonneg k
  have hb := h (-k)
  rw [freqLen_neg] at hb
  rw [norm_mul,mul_one_div,le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (fourier_order φ (n+3) k) (Nat.cast_nonneg n))
  rw [pow_add]
  exact le_of_eq (by ring)

theorem action_add (w : TorusDist) (φ ψ : Test) :
    w.action (plusTest φ ψ) = w.action φ + w.action ψ := by
  have h (k : Frequency) : fourierT (plusTest φ ψ).val k = fourierT φ.val k + fourierT ψ.val k := by
    have he := fourierT_sub (φ.val + ψ.val) ψ.val k
    rw [add_sub_cancel_right] at he
    exact (eq_sub_iff_add_eq.mp he).symm
  simp only [action,pairT,h,mul_add]
  exact (w.summable φ).tsum_add (w.summable ψ)

theorem action_smul (w : TorusDist) (c : ℂ) (φ : Test) :
    w.action (scaleTest c φ) = c * w.action φ := by
  simp only [action,pairT,scaleTest,fourierT_smul,← tsum_mul_left]
  exact tsum_congr fun _ => by ring

end Kawasaki.TorusDist

