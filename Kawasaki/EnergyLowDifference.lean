import Kawasaki.EnergyLowWaves

/-! An H¹ to L⁴ estimate for differences of smooth projections. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}

def filterDiff (ρ : Plane → ℝ) (m n : ℕ) (p : Phase) :=
  row ρ m (spectrum 0 p) - row ρ n (spectrum 0 p)

theorem profile_gap (H : Cutoff ρ) (hm : 0 < m) (hn : 0 < n)
    (hm' : 2*m ≤ R) (hn' : 2*n ≤ R) (hN : 2*R ≤ N) (p : Phase) :
    let w := waves R N (filterDiff ρ m n p)
    ‖profile ρ m p - profile ρ n p‖^4 = two (w*w)^2 := by
  intro w
  let f := low ρ m p - low ρ n p
  have hf : covers (freqBox R) (fourierT f) := by
    intro k hk
    rw [show f = _ from rfl,fourierT_sub,
      low_covers ρ m p _ (fun h => hk (freqBox_mono hm' h)),
      low_covers ρ n p _ (fun h => hk (freqBox_mono hn' h)),sub_zero]
  have hh (j : Grid N) : (w j : ℂ) = f (gridPoint j) := by
    have hw : w j = lowReal ρ m p (gridPoint j) - lowReal ρ n p (gridPoint j) := by
      rw [low_waves H hm hm',low_waves H hn hn']
      simp only [w,waves,filterDiff,series,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    simp only [hw,Complex.ofReal_sub,lowReal_eq H,f,ContinuousMap.sub_apply]
  have he := sampling_sq (N := N) (F := f^2)
    (fun k hk => (hf.pow 2) k (fun hk' => hk (freqBox_mono hN hk')))
  have ha : cx (w*w) = fun j => (f^2) (gridPoint j) := by
    funext j; simp only [cx,Pi.mul_apply,Complex.ofReal_mul,hh,ContinuousMap.mul_apply,sq]
  rw [two,second_sq,ha,he,profile,profile,← map_sub,fourth_norm]
  apply integral_congr_ae
  filter_upwards with v
  simp only [f,ContinuousMap.pow_apply,norm_pow,← pow_mul,ContinuousMap.sub_apply,
    ← lowReal_eq H,← Complex.ofReal_sub,Complex.norm_real]

theorem profile_grad (H : Cutoff ρ) (hm : 0 < m) (hn : 0 < n)
    (hm' : 2*m ≤ R) (hn' : 2*n ≤ R) (p : Phase) :
    ‖profile ρ m p - profile ρ n p‖^2 ≤
      2*fourthCost * grad R (filterDiff ρ m n p) := by
  let w := waves R (2*R) (filterDiff ρ m n p)
  have hw : ‖profile ρ m p - profile ρ n p‖^2 ≤ two (w*w) := by
    apply le_of_sq_le_sq _ (two_nonneg _)
    rw [← pow_mul]
    exact (profile_gap H hm hn hm' hn' le_rfl p).le
  refine hw.trans ?_
  rw [two,cx_mul]
  apply (fourth _ _).trans
  have hh := mul_le_mul_of_nonneg_left (one_le_grad (by omega : R ≤ 2*R)
    (filterDiff ρ m n p)) fourth_nn
  change fourthCost * one w ^ 2 ≤ _ at hh
  change fourthCost * one w * one w ≤ _
  linarith

end Kawasaki.Energy

