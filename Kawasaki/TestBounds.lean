import Kawasaki.ObservableModulus
import Kawasaki.Equilibrium

/-! Uniform deterministic bounds on a heat-bath field test. The
gradient bound also applies to lattice-dependent tests. -/
open MeasureTheory Filter Finset Real
open scoped Topology
noncomputable section
namespace Kawasaki
open JumpSystem
variable {N : ℕ} {a d b L : ℝ}

def testVariance (a d L : ℝ) := 1/(a*d^2) * (8*L^2)
def testJump (d b L ε : ℝ) := ε^3 / amplitude d b ε * 2 * L

theorem testJump_nonneg (hd : 0 < d) (hl : 0 ≤ L) (b : ℝ) (N : ℕ) :
    0 ≤ testJump d b L (mesh N) := by
  have := mesh_pos N
  unfold testJump amplitude
  positivity

theorem testJump_limit {size : ℕ → ℕ} (hn : Tendsto size atTop atTop) (hb : b < 1) (d L : ℝ) :
    Tendsto (fun n => testJump d b L (mesh (size n))) atTop (𝓝 0) := by
  have h0 : 0 < 3-b := by linarith
  have hl := (mesh_tendsto.comp hn).rpow_const (.inr h0.le)
  rw [zero_rpow h0.ne'] at hl
  have ht := ((hl.div_const d).mul_const 2).mul_const L
  simp only [zero_div,zero_mul,Function.comp_apply] at ht
  refine ht.congr fun n => ?_
  rw [testJump,amplitude,rpow_sub (mesh_pos _)]
  simp only [Real.rpow_ofNat,div_eq_mul_inv,mul_inv_rev]
  ring

namespace Kac
variable (K : Kac (Grid N)) (β : ℝ) (m : ℤ) (ha : 0 < a) (hd : 0 < d)
    {φ : Grid N → ℝ}

include hd in
theorem field_jump (hl : ∀ i x, |grad (mesh N) (axes N i) (K.apply φ) x| ≤ L)
    (σ : Config (Grid N)) (z : Grid N × Fin 2) :
    let f := K.fieldTest (mesh N) (amplitude d b (mesh N)) φ
    |f (exch (bonds (axes N) z).1 (bonds (axes N) z).2 σ) - f σ| ≤ testJump d b L (mesh N) := by
  have he := mesh_pos N
  have hp : 0 ≤ mesh N ^ 3 / amplitude d b (mesh N) := by unfold amplitude; positivity
  dsimp only [bonds]
  rw [fieldTest_grad _ _ _ he.ne',abs_mul,abs_mul,abs_of_nonneg hp,testJump]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (spin_diff_le _ _ _) hp)
    (hl _ _) (abs_nonneg _) (by positivity)

theorem field_bounds (b : ℝ) (hl : ∀ i x, |grad (mesh N) (axes N i) (K.apply φ) x| ≤ L)
    (hd : 0 < d) :
    K.HeatBounds β (bonds (axes N)) (accel_positive ha b N) m
      (K.fieldTest (mesh N) (amplitude d b (mesh N)) φ)
      (testVariance a d L) (testJump d b L (mesh N)) := by
  intro σ _
  have hu := K.field_jump (b := b) hd hl σ
  refine ⟨?_,hu⟩
  rw [heatSystem_bracket]
  let U := testJump d b L (mesh N)
  have he := mesh_pos N
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum (g := fun _ => U^2) ?_)
    (accel_positive ha b N).le) ?_
  · intro z _
    rw [mul_assoc,← sq]
    exact (mul_le_of_le_one_left (sq_nonneg _) (K.rate_bounds β _ _ σ).2.le).trans
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu z) 2)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat,mesh_card,testVariance,← noise_balance he a d b]
  unfold U testJump
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)

theorem poly_bounds (hk : K.TranslationInvariant) (b : ℝ) (s : Finset Frequency) (z : Spectrum)
    (hl : ∀ i x, |grad (mesh N) (axes N i) (gridPoly N s z) x| ≤ L) (hd : 0 < d) :
    K.HeatBounds β (bonds (axes N)) (accel_positive ha b N) m
      (K.observable d b s z) (testVariance a d L) (testJump d b L (mesh N)) := by
  apply K.field_bounds β m ha b _ hd
  intro i x
  rw [← K.apply_grad hk]
  exact K.apply_bounded (hl i) _

end Kac
end Kawasaki
